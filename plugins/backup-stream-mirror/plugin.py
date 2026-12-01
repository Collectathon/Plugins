"""Backup Stream Mirror — pair backup-group streams behind primary channels.

Formerly published/developed as "PPV Backup Mirror"; renamed in 0.7.2. The
plugin folder slug is backup-stream-mirror and the durable data key follows it.

Anchor rules
------------
The anchor is the first bound stream by ChannelStream.order whose stream group
is NOT one of the mapped backup groups. If no such row exists, or it is stale,
the channel is skipped with an explicit reason. A channel is therefore never
matched against itself, and a backup stream can never become the anchor.

Cleanup rules
-------------
cleanup_stale off                 -> nothing is ever removed.
cleanup_stale on, toggle off      -> removals happen only when a match was found.
cleanup_stale on, toggle on       -> removals also happen when no match was found,
                                     which removes every backup link on the channel.

Skipped channels (no anchor, stale anchor, manual alternates) never reach
cleanup, whatever the toggle says.

Lifecycle
---------
on_leader_acquired starts the cron scheduler as a persistent service;
on_leader_lost and stop() clear the context so a lingering thread cannot
dispatch work for a plugin that is shutting down. Dispatcharr calls stop() on
disable, delete, and reload; without it, teardown falls back to
run("stop", {}, context), which this class also answers.

Settings fields are built by get_fields() at discovery time. get_fields must
never swallow an exception and return [] -- an empty result silently falls back
to the manifest fields, which have no options.
"""

import csv
import fcntl
import json
import os
import re
import time
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone

from django.db import transaction
from django.db.models import Count

try:
    from zoneinfo import ZoneInfo
except Exception:  # pragma: no cover
    ZoneInfo = None

try:
    from rapidfuzz import fuzz as _rf_fuzz
    from rapidfuzz import process as _rf_process

    HAVE_RAPIDFUZZ = True
except Exception:
    HAVE_RAPIDFUZZ = False

from difflib import SequenceMatcher

FUZZ_ENGINE = "rapidfuzz" if HAVE_RAPIDFUZZ else "difflib"

PREFIX = re.compile(r"^\s*[a-z]*\s*\d+\s*[:.\-]\s*", re.I)
TAIL = re.compile(r"\s*[@(].*$")
NONWORD = re.compile(r"[^a-z0-9]+")

SNAP = "snapshot.json"
PREV = "snapshot-prev.json"
REPORT = "last-report.json"
STATE = "state.json"
LOCK = ".run.lock"

SETTINGS_TTL = 60
DEFAULT_ALARM_RUNS = 3

MONTHS = {
    "jan": 1, "feb": 2, "mar": 3, "apr": 4, "may": 5, "jun": 6,
    "jul": 7, "aug": 8, "sep": 9, "oct": 10, "nov": 11, "dec": 12,
}
DAYS = {"sun": 0, "mon": 1, "tue": 2, "wed": 3, "thu": 4, "fri": 5, "sat": 6}
CRON_ALIASES = {
    "@minutely": "* * * * *",
    "@hourly": "0 * * * *",
    "@daily": "0 0 * * *",
    "@midnight": "0 0 * * *",
    "@weekly": "0 0 * * 0",
    "@monthly": "0 0 1 * *",
    "@yearly": "0 0 1 1 *",
    "@annually": "0 0 1 1 *",
}


class CronError(ValueError):
    pass


def _clean(name, strip_prefix=True):
    if not name:
        return ""
    s = name.lower()
    if strip_prefix:
        s = PREFIX.sub("", s)
    s = TAIL.sub("", s)
    return NONWORD.sub(" ", s).strip()


def nkey(name, strip_prefix=True):
    s = _clean(name, strip_prefix)
    if not s:
        return None
    tokens = sorted({t for t in s.split() if t})
    return "|".join(tokens) or None


def _num(value):
    if value in (None, ""):
        return None
    try:
        return float(value)
    except (TypeError, ValueError):
        return None


# ── cron ──────────────────────────────────────────────────────────
def _tok(text, lo, hi, names=None):
    t = text.strip().lower()
    if names and t in names:
        return names[t]
    try:
        v = int(t)
    except ValueError:
        raise CronError("bad value %r" % text)
    if v < lo or v > hi:
        raise CronError("value %d outside %d-%d" % (v, lo, hi))
    return v


def _cron_field(expr, lo, hi, names=None):
    values = set()
    for part in expr.split(","):
        part = part.strip()
        if not part:
            raise CronError("empty list item")
        step = 1
        if "/" in part:
            part, step_s = part.split("/", 1)
            try:
                step = int(step_s)
            except ValueError:
                raise CronError("bad step %r" % step_s)
            if step < 1:
                raise CronError("step must be >= 1")
        if part == "*":
            start, end = lo, hi
        elif "-" in part:
            a, b = part.split("-", 1)
            start, end = _tok(a, lo, hi, names), _tok(b, lo, hi, names)
        else:
            start = end = _tok(part, lo, hi, names)
        if start > end:
            raise CronError("range start greater than end")
        values.update(range(start, end + 1, step))
    return values


def parse_cron(expr):
    text = str(expr or "").strip()
    if not text:
        raise CronError("empty cron expression")
    if text.startswith("@"):
        alias = CRON_ALIASES.get(text.lower())
        if not alias:
            raise CronError("unknown alias %r" % text)
        text = alias
    parts = text.split()
    if len(parts) != 5:
        raise CronError("expected 5 fields, got %d" % len(parts))

    minute = _cron_field(parts[0], 0, 59)
    hour = _cron_field(parts[1], 0, 23)
    dom = _cron_field(parts[2], 1, 31)
    month = _cron_field(parts[3], 1, 12, MONTHS)
    dow = {0 if d == 7 else d for d in _cron_field(parts[4], 0, 7, DAYS)}

    return {
        "minute": minute, "hour": hour, "dom": dom, "month": month, "dow": dow,
        "dom_star": parts[2] == "*", "dow_star": parts[4] == "*",
        "text": text,
    }


def _day_matches(spec, dt):
    if dt.month not in spec["month"]:
        return False
    dom_ok = dt.day in spec["dom"]
    dow_ok = ((dt.weekday() + 1) % 7) in spec["dow"]
    if spec["dom_star"] and spec["dow_star"]:
        return True
    if spec["dom_star"]:
        return dow_ok
    if spec["dow_star"]:
        return dom_ok
    return dom_ok or dow_ok


def next_run(spec, tz, after=None):
    cur = (after or datetime.now(tz)).astimezone(tz).replace(second=0, microsecond=0)
    cur = cur + timedelta(minutes=1)
    day = cur.replace(hour=0, minute=0)
    for _ in range(367):
        if _day_matches(spec, day):
            for h in sorted(spec["hour"]):
                for m in sorted(spec["minute"]):
                    cand = day.replace(hour=h, minute=m)
                    if cand >= cur:
                        return cand
        day = day + timedelta(days=1)
    return None


def local_tz():
    try:
        from django.conf import settings as dj

        name = getattr(dj, "TIME_ZONE", None) or "UTC"
        if ZoneInfo is not None:
            return ZoneInfo(name)
    except Exception:
        pass
    return timezone.utc


def tz_name(tz):
    return getattr(tz, "key", None) or str(tz)


# ── fuzzy helpers ─────────────────────────────────────────────────
def _top2_rapid(query, idx):
    """Top two candidates for `query` inside one backup index."""
    choices = idx["choices"]
    if not choices:
        return []
    res = _rf_process.extract(
        query, choices, scorer=_rf_fuzz.token_sort_ratio, limit=2, score_cutoff=0
    )
    out = []
    for _choice, score, i in res:
        item = idx["items"][i]
        out.append((float(score), item[1], item[2]))
    return out


def _top2_difflib(query, idx, query_tokens, cap):
    """Top two candidates, prefiltered by token overlap (no shared token = no match)."""
    shortlist = idx["token_map"]
    best = second = None
    checked = 0
    for token in sorted(query_tokens):
        for item in shortlist.get(token, ()):  # item = (norm, sid, sname, tokens)
            checked += 1
            if checked > cap:
                break
            s = SequenceMatcher(None, query, item[0]).ratio() * 100.0
            cand = (s, item[1], item[2])
            if best is None or s > best[0]:
                second, best = best, cand
            elif second is None or s > second[0]:
                second = cand
        if checked > cap:
            break
    return [c for c in (best, second) if c is not None]


@contextmanager
def run_lock(data_dir, blocking=True):
    os.makedirs(data_dir, exist_ok=True)
    handle = open(os.path.join(data_dir, LOCK), "w")
    try:
        flags = fcntl.LOCK_EX | (0 if blocking else fcntl.LOCK_NB)
        try:
            fcntl.flock(handle, flags)
        except BlockingIOError:
            yield False
            return
        yield True
    finally:
        try:
            fcntl.flock(handle, fcntl.LOCK_UN)
        finally:
            handle.close()


class Plugin:
    name = "Backup Stream Mirror"
    version = "0.7.3"
    description = (
        "Pairs backup-group streams behind primary channels by bound stream name, "
        "with synced-only group pickers, per-group mapping, fuzzy matching, "
        "cron scheduling, and alarms."
    )

    _fields_error = None
    _ctx = None

    # ══════════════════════════════════════════════════════════════
    # synced-only group options
    # ══════════════════════════════════════════════════════════════
    @staticmethod
    def _synced_options():
        from apps.channels.models import (
            Channel, ChannelGroup, ChannelGroupM3UAccount, Stream,
        )

        synced = set(
            ChannelGroupM3UAccount.objects.filter(enabled=True, is_stale=False)
            .values_list("channel_group_id", flat=True)
        )
        names = dict(
            ChannelGroup.objects.filter(id__in=synced).values_list("id", "name")
        )
        p_counts = dict(
            Channel.objects.filter(channel_group_id__in=synced)
            .values("channel_group_id")
            .annotate(n=Count("id"))
            .values_list("channel_group_id", "n")
        )
        b_counts = dict(
            Stream.objects.filter(channel_group_id__in=synced, is_stale=False)
            .exclude(name="")
            .values("channel_group_id")
            .annotate(n=Count("id"))
            .values_list("channel_group_id", "n")
        )

        primary = sorted(
            (
                {"value": str(gid), "label": "%s — %d channels" % (names[gid], n)}
                for gid, n in p_counts.items()
                if gid in names
            ),
            key=lambda o: o["label"].lower(),
        )
        backup = sorted(
            (
                {"value": str(gid), "label": "%s — %d streams" % (names[gid], n)}
                for gid, n in b_counts.items()
                if gid in names
            ),
            key=lambda o: o["label"].lower(),
        )
        return primary, backup, len(synced)

    # ══════════════════════════════════════════════════════════════
    # settings
    # ══════════════════════════════════════════════════════════════
    def get_fields(self, context):
        try:
            fields = self._build_fields(context)
            self._fields_error = None
            return fields
        except Exception as exc:
            self._fields_error = "%s: %s" % (type(exc).__name__, exc)
            try:
                context["logger"].exception("get_fields failed")
            except Exception:
                pass
            return [
                {
                    "id": "fields_error",
                    "type": "info",
                    "label": "Field building failed",
                    "help_text": "get_fields raised %s. Fix this first: the pickers "
                                 "cannot be built." % self._fields_error,
                }
            ]

    def _build_fields(self, context):
        from apps.channels.models import ChannelProfile
        from core.models import StreamProfile

        log = context["logger"]
        primary_opts, backup_opts, synced_n = self._synced_options()

        popts = [{"value": "", "label": "All channels"}]
        try:
            popts += [
                {"value": str(i), "label": n}
                for i, n in ChannelProfile.objects.order_by("name").values_list("id", "name")
            ]
        except Exception:
            log.exception("could not list channel profiles")

        sopts = [{"value": "", "label": "Leave unchanged"}]
        try:
            sopts += [
                {"value": str(i), "label": n}
                for i, n in StreamProfile.objects.order_by("name").values_list("id", "name")
            ]
        except Exception:
            log.exception("could not list stream profiles")

        snopts = [
            {"value": "", "label": "Newest (snapshot.json)"},
            {"value": "__prev__", "label": "Previous (snapshot-prev.json)"},
        ]
        data_dir = context.get("data_dir")
        if data_dir and os.path.isdir(data_dir):
            try:
                files = sorted(
                    (
                        f for f in os.listdir(data_dir)
                        if f.startswith("snapshot-") and f.endswith(".json")
                    ),
                    reverse=True,
                )[:20]
                snopts += [{"value": f, "label": f} for f in files]
            except OSError:
                pass

        return [
            {
                "id": "build_note",
                "type": "info",
                "label": "Built from synced data",
                "help_text": "%d synced channel groups: %d offerable as primary, "
                             "%d offerable as backup. Timezone %s. Validate reports the "
                             "next scheduled run. Reload the plugin after a provider "
                             "refresh adds groups."
                             % (synced_n, len(primary_opts), len(backup_opts),
                                tz_name(local_tz())),
            },

            {"id": "sec_map", "label": "Group mapping", "type": "section"},
            {
                "id": "group_map",
                "label": "Primary → backup pairs",
                "type": "table",
                "default": [],
                "section": "sec_map",
                "help_text": "One row per pair. Only groups enabled in an M3U account and not stale are listed. "
                             "A channel in the primary group can only match streams from its own backup group.",
                "columns": [
                    {"id": "primary", "label": "Primary channel group",
                     "type": "select", "options": primary_opts},
                    {"id": "backup", "label": "Backup stream group",
                     "type": "select", "options": backup_opts},
                ],
            },
            {
                "id": "channel_profile_id", "label": "Channel profile", "type": "select",
                "default": "", "section": "sec_map", "options": popts,
                "help_text": "Restrict processing to channels enabled in one profile.",
            },

            {"id": "sec_match", "label": "Matching", "type": "section"},
            {"id": "strip_prefix", "label": "Strip slot prefix", "type": "boolean",
             "default": True, "section": "sec_match",
             "help_text": "Remove leading 'NBA 03:' style slot labels before comparing names."},
            {"id": "fuzzy_enabled", "label": "Fuzzy fallback", "type": "boolean",
             "default": True, "section": "sec_match",
             "help_text": "When no exact name key matches, try a similarity score. Only a unique winner is accepted."},
            {"id": "fuzzy_threshold", "label": "Fuzzy threshold (0-100)", "type": "number",
             "default": 85, "section": "sec_match"},
            {"id": "fuzzy_margin", "label": "Minimum lead over runner-up", "type": "number",
             "default": 5, "section": "sec_match"},

            {"id": "sec_behav", "label": "Behaviour", "type": "section"},
            {"id": "cleanup_stale", "label": "Remove backups that no longer match",
             "type": "boolean", "default": True, "section": "sec_behav",
             "help_text": "Removes backup-group links that do not match the anchor. By default this "
                          "only happens when a match was found, so a failed match never deletes a "
                          "working backup."},
            {"id": "cleanup_without_match",
             "label": "Also remove backups when no match is found",
             "type": "boolean", "default": False, "section": "sec_behav",
             "help_text": "Off: a channel with no match keeps its existing backup links and only "
                          "raises an alarm. On: every backup-group link on that channel is removed "
                          "on the same run, so a provider rename or a missed fuzzy match deletes a "
                          "working failover. The next successful run re-adds it, which churns stream "
                          "order. Leave off unless you want v0.6 behaviour."},
            {"id": "respect_manual", "label": "Skip channels with manual alternates",
             "type": "boolean", "default": True, "section": "sec_behav"},
            {"id": "alarm_after_runs", "label": "Alarm after N unmatched runs",
             "type": "number", "default": DEFAULT_ALARM_RUNS, "section": "sec_behav",
             "help_text": "Consecutive runs with no match before the run reports a warning. "
                          "Counts every unmatched run, not only anchor changes."},
            {"id": "auto_on_refresh", "label": "Run after M3U refresh (event only)",
             "type": "boolean", "default": True, "section": "sec_behav",
             "help_text": "Controls the m3u_refresh event only. The cron schedule below runs "
                          "regardless of this setting."},

            {"id": "sec_sched", "label": "Schedule", "type": "section"},
            {"id": "schedule_enabled", "label": "Periodic run", "type": "boolean",
             "default": False, "section": "sec_sched",
             "help_text": "Evaluated by the leader service, independent of auto_on_refresh. "
                          "No cron row, no button."},
            {"id": "schedule_cron", "label": "Cron expression", "type": "string",
             "default": "*/30 * * * *", "section": "sec_sched",
             "placeholder": "*/30 * * * *",
             "help_text": "minute hour day-of-month month day-of-week. Supports lists, ranges, steps, "
                          "and @hourly / @daily / @weekly / @monthly. Uses the Dispatcharr TIME_ZONE."},

            {"id": "sec_adv", "label": "Advanced", "type": "section", "collapsed": True},
            {"id": "apply_stream_profile", "label": "Assign a stream profile",
             "type": "boolean", "default": False, "section": "sec_adv",
             "help_text": "Overrides Channel.stream_profile for paired channels and is recorded in the "
                          "snapshot. A redirect profile removes Dispatcharr from the playback path, "
                          "so proxy failover stops working."},
            {"id": "stream_profile_id", "label": "Stream profile", "type": "select",
             "default": "", "options": sopts, "section": "sec_adv"},
            {"id": "snapshot_choice", "label": "Snapshot for Restore", "type": "select",
             "default": "", "options": snopts, "section": "sec_adv",
             "help_text": "The list rebuilds on plugin reload. Restore also reverts stream profiles "
                          "when the snapshot contains them."},
            {"id": "fuzzy_max_candidates", "label": "Fuzzy candidate cap",
             "type": "number", "default": 4000, "section": "sec_adv",
             "help_text": "Per backup group. rapidfuzz handles this cheaply; the difflib fallback is "
                          "prefiltered by token overlap and capped at this many comparisons."},
        ]

    # ══════════════════════════════════════════════════════════════
    # entry point
    # ══════════════════════════════════════════════════════════════
    def run(self, action, params, context):
        settings = context["settings"]
        try:
            if action == "stop":
                self.stop(context)
                return {"status": "ok", "message": "stopped"}
            if action == "validate":
                return self._validate(settings, context)
            if action == "test":
                return self._execute(settings, context, write=False)
            if action == "pair":
                return self._execute(settings, context, write=True)
            if action == "restore":
                return self._restore(settings, context)
            if action == "on_m3u_refresh":
                if not settings.get("auto_on_refresh", True):
                    return {"status": "ok", "skipped": "auto-run disabled"}
                return self._execute(settings, context, write=True, event=True)
        except ValueError as exc:
            return {"status": "error", "message": str(exc)}
        except Exception as exc:
            try:
                context["logger"].exception("action %s failed", action)
            except Exception:
                pass
            return {"status": "error", "message": "%s: %s" % (type(exc).__name__, exc)}
        return {"status": "error", "message": "unknown action %s" % action}

    # ══════════════════════════════════════════════════════════════
    # lifecycle
    # ══════════════════════════════════════════════════════════════
    def stop(self, context):
        """Called on disable, delete, and reload.

        Dispatcharr tears the persistent service down itself; this drops the
        context reference so a scheduler thread that has not noticed the stop
        event yet cannot dispatch work for a plugin being shut down.
        """
        self._ctx = None
        log = context.get("logger")
        if log is not None:
            try:
                log.info("bsm: stop requested, scheduler context cleared")
            except Exception:
                pass

    def on_leader_acquired(self, context):
        self._ctx = context
        context["start_service"](self._scheduler, name="bsm-scheduler")

    def on_leader_lost(self, context):
        self._ctx = None

    # ══════════════════════════════════════════════════════════════
    # scheduler: cron in the leader service, settings polled at most 60 s
    # ══════════════════════════════════════════════════════════════
    def _scheduler(self, stop_event):
        ctx = getattr(self, "_ctx", None)
        if ctx is None:
            return
        log = ctx["logger"]
        log.info("bsm-scheduler started")

        settings = None
        signature = None
        spec = next_at = None
        last_read = 0.0

        while not stop_event.is_set():
            # stop() and on_leader_lost() clear _ctx; honour that promptly.
            if getattr(self, "_ctx", None) is None:
                log.info("bsm-scheduler: context cleared, exiting")
                break

            now_mono = time.monotonic()
            if settings is None or (now_mono - last_read) >= SETTINGS_TTL:
                try:
                    settings = dict(ctx["get_settings"]())
                    last_read = now_mono
                except Exception:
                    log.warning("scheduler: settings unavailable, retrying")
                    if stop_event.wait(SETTINGS_TTL):
                        break
                    continue

                enabled = bool(settings.get("schedule_enabled"))
                expr = str(settings.get("schedule_cron") or "").strip()
                tz = local_tz()
                sig = (enabled, expr, tz_name(tz))
                if sig != signature:
                    signature = sig
                    spec = next_at = None
                    if enabled and expr:
                        try:
                            spec = parse_cron(expr)
                            next_at = next_run(spec, tz)
                            log.info("scheduler: cron %r -> next %s", expr, next_at)
                        except CronError as exc:
                            log.error("scheduler: invalid cron %r: %s", expr, exc)
                    else:
                        log.info("scheduler: disabled or no cron")

            tz = local_tz()
            now = datetime.now(tz)
            if spec is None or next_at is None:
                wait = SETTINGS_TTL
            elif now >= next_at:
                if getattr(self, "_ctx", None) is None:
                    break
                try:
                    ctx["dispatch_scheduled_task"]("pair", {})
                    log.info("scheduler: queued pair for %s", next_at)
                except Exception:
                    log.exception("scheduler: dispatch failed")
                next_at = next_run(spec, tz, after=now)
                log.info("scheduler: next run %s", next_at)
                wait = SETTINGS_TTL
            else:
                wait = min(SETTINGS_TTL, (next_at - now).total_seconds())

            if stop_event.wait(max(1, wait)):
                break

        log.info("bsm-scheduler stopped")

    # ══════════════════════════════════════════════════════════════
    # configuration resolution
    # ══════════════════════════════════════════════════════════════
    def _mapping(self, settings):
        pairs, notes = [], []
        for row in settings.get("group_map") or []:
            p, b = row.get("primary"), row.get("backup")
            try:
                pairs.append((int(p), int(b)))
            except (TypeError, ValueError):
                notes.append("ignored mapping row with non-numeric ids: %r" % (row,))
        if not pairs:
            raise ValueError("the mapping table is empty — add at least one primary → backup row")
        return pairs, notes

    def _profile_channel_ids(self, settings):
        from apps.channels.models import ChannelProfile, ChannelProfileMembership

        pid = str(settings.get("channel_profile_id") or "").strip()
        if not pid:
            return None
        try:
            pid_i = int(pid)
        except ValueError:
            raise ValueError("channel profile %r is not a valid id" % pid)
        if not ChannelProfile.objects.filter(id=pid_i).exists():
            raise ValueError("channel profile %s no longer exists" % pid_i)
        return set(
            ChannelProfileMembership.objects.filter(
                channel_profile_id=pid_i, enabled=True
            ).values_list("channel_id", flat=True)
        )

    def _channels(self, settings, primary_gids):
        from apps.channels.models import Channel

        allowed = self._profile_channel_ids(settings)
        qs = Channel.objects.filter(channel_group_id__in=list(primary_gids))
        if allowed is not None:
            qs = qs.filter(id__in=allowed)
        return list(
            qs.only("id", "name", "channel_number", "channel_group_id")
            .order_by("channel_number", "id")
        )

    @staticmethod
    def _rows_by_channel(channel_ids):
        """One query for every ChannelStream row of every scoped channel."""
        from apps.channels.models import ChannelStream

        out = {}
        if not channel_ids:
            return out
        qs = (
            ChannelStream.objects.filter(channel_id__in=list(channel_ids))
            .select_related("stream")
            .order_by("channel_id", "order", "id")
        )
        for row in qs:
            out.setdefault(row.channel_id, []).append(row)
        return out

    def _index_for(self, backup_gid, strip):
        from apps.channels.models import Stream

        exact, names, items, dupes = {}, {}, [], []
        token_map = {}
        total = 0
        for sid, sname in (
            Stream.objects.filter(channel_group_id=backup_gid, is_stale=False)
            .values_list("id", "name")
        ):
            total += 1
            k = nkey(sname, strip)
            if not k:
                continue
            if k in exact:
                dupes.append({"key": k, "kept": exact[k], "dropped": sid, "name": sname})
                continue
            exact[k] = sid
            names[k] = sname
            norm = _clean(sname, strip)
            if norm:
                item = (norm, sid, sname, frozenset(norm.split()))
                items.append(item)
                for token in item[3]:
                    token_map.setdefault(token, []).append(item)

        return {
            "gid": backup_gid,
            "exact": exact,
            "names": names,
            "items": items,
            "choices": [it[0] for it in items] if HAVE_RAPIDFUZZ else [],
            "token_map": token_map,
            "dupes": dupes,
            "total": total,
        }

    def _fuzzy_pick(self, query, sources, threshold, margin, cap):
        """Return (stream_id, name, score, runner_up) or (None, None, None, runner_up)."""
        if not query:
            return None, None, None, None
        query_tokens = frozenset(query.split())
        best = second = None
        seen = set()

        for idx in sources:
            if HAVE_RAPIDFUZZ:
                cands = _top2_rapid(query, idx)
            else:
                if len(idx["items"]) > cap:
                    cands = _top2_difflib(query, idx, query_tokens, cap)
                else:
                    cands = _top2_difflib(query, idx, query_tokens, max(cap, len(idx["items"])))
            for cand in cands:
                if cand[1] in seen:
                    continue
                seen.add(cand[1])
                if best is None or cand[0] > best[0]:
                    second, best = best, cand
                elif second is None or cand[0] > second[0]:
                    second = cand

        runner_up = (
            {"score": round(second[0], 1), "name": second[2]} if second else None
        )
        if best and best[0] >= threshold:
            if second is None or (best[0] - second[0]) >= margin:
                return best[1], best[2], best[0], runner_up
        return None, None, None, runner_up

    # ══════════════════════════════════════════════════════════════
    # validate
    # ══════════════════════════════════════════════════════════════
    def _validate(self, settings, context):
        from apps.channels.models import ChannelGroup

        log = context["logger"]
        errors, warnings, notes = [], [], []

        if self._fields_error:
            errors.append("get_fields failed at last discovery: %s" % self._fields_error)

        try:
            pairs, map_notes = self._mapping(settings)
        except ValueError as exc:
            return {"status": "error", "message": str(exc)}
        notes.extend(map_notes)

        primary_opts, backup_opts, synced_n = self._synced_options()
        synced_ids = {int(o["value"]) for o in primary_opts} | {
            int(o["value"]) for o in backup_opts
        }
        known = dict(ChannelGroup.objects.values_list("id", "name"))

        for p, b in pairs:
            if p == b:
                errors.append("group '%s' is mapped to itself" % known.get(p, p))
            for gid, role in ((p, "primary"), (b, "backup")):
                if gid not in known:
                    errors.append("%s group id %s no longer exists" % (role, gid))
                elif gid not in synced_ids:
                    warnings.append(
                        "%s group '%s' is disabled or stale in its M3U account — "
                        "it is not being synced" % (role, known.get(gid, gid))
                    )

        try:
            self._profile_channel_ids(settings)
        except ValueError as exc:
            errors.append(str(exc))

        spid = str(settings.get("stream_profile_id") or "").strip()
        if settings.get("apply_stream_profile") and not spid:
            errors.append("'Assign a stream profile' is on but no profile is selected")
        if spid and spid.isdigit():
            from core.models import StreamProfile

            prof = StreamProfile.objects.filter(id=int(spid)).first()
            if prof is None:
                errors.append("stream profile id %s no longer exists" % spid)
            else:
                try:
                    if prof.is_redirect():
                        warnings.append(
                            "stream profile '%s' is a redirect profile — Dispatcharr leaves "
                            "the playback path, so failover no longer applies" % prof.name
                        )
                except Exception:
                    pass

        if settings.get("schedule_enabled"):
            expr = str(settings.get("schedule_cron") or "").strip()
            if not expr:
                errors.append("Periodic run is on but the cron expression is empty")
            else:
                try:
                    spec = parse_cron(expr)
                    nxt = next_run(spec, local_tz())
                    notes.append(
                        "cron '%s' -> next run %s"
                        % (expr, nxt.strftime("%Y-%m-%d %H:%M %Z") if nxt else "never")
                    )
                except CronError as exc:
                    errors.append("cron expression invalid: %s" % exc)
        else:
            notes.append("cron schedule disabled")

        threshold = _num(settings.get("fuzzy_threshold"))
        margin = _num(settings.get("fuzzy_margin"))
        cap = int(_num(settings.get("fuzzy_max_candidates")) or 4000)
        notes.append(
            "matching: exact keys, fuzzy %s threshold %s margin %s cap %d"
            % ("on" if settings.get("fuzzy_enabled", True) else "off",
               int(threshold if threshold is not None else 85),
               int(margin if margin is not None else 5), cap)
        )

        if settings.get("cleanup_stale", True):
            notes.append(
                "cleanup: on, %s"
                % ("removes backups even without a match"
                   if settings.get("cleanup_without_match")
                   else "only removes backups when a match was found")
            )
        else:
            notes.append("cleanup: off, nothing is removed")

        strip = bool(settings.get("strip_prefix", True))
        backup_gids = {b for _, b in pairs}
        total_backup = unique_keys = dupe_count = 0
        for b in sorted(backup_gids):
            idx = self._index_for(b, strip)
            total_backup += idx["total"]
            unique_keys += len(idx["exact"])
            dupe_count += len(idx["dupes"])
        if total_backup == 0:
            errors.append("mapped backup groups contain no synced streams")
        elif unique_keys == 0:
            errors.append("no synced backup stream has a usable name")
        if dupe_count:
            warnings.append(
                "%d backup names collapse to an existing key and are not matched" % dupe_count
            )

        primary_gids = {p for p, _ in pairs}
        try:
            channels = self._channels(settings, primary_gids)
        except ValueError as exc:
            return {"status": "error", "message": str(exc)}

        if not channels:
            errors.append("no channels match the mapped groups and profile")

        rows_by_ch = self._rows_by_channel([ch.id for ch in channels])
        bound = sum(1 for ch in channels if rows_by_ch.get(ch.id))
        no_anchor = 0
        for ch in channels:
            rows = rows_by_ch.get(ch.id) or []
            if rows and not any(r.stream.channel_group_id not in backup_gids for r in rows):
                no_anchor += 1
        if no_anchor:
            warnings.append(
                "%d channels have only backup-group streams bound and will be skipped" % no_anchor
            )

        if settings.get("cleanup_without_match"):
            warnings.append(
                "cleanup without a match is enabled — every backup link is removed on a "
                "channel where matching fails that run, including after a provider rename"
            )

        notes.append("mapping rows: %d" % len(pairs))
        notes.append("synced groups visible: %d (%d primary-eligible, %d backup-eligible)"
                     % (synced_n, len(primary_opts), len(backup_opts)))
        notes.append("channels in scope: %d (%d with a bound stream)" % (len(channels), bound))
        notes.append(
            "backup streams indexed: %d unique keys from %d streams (%d duplicate names dropped)"
            % (unique_keys, total_backup, dupe_count)
        )
        notes.append("fuzzy engine: %s" % FUZZ_ENGINE)

        log.info("validate: errors=%s warnings=%s", errors, warnings)
        return {
            "status": "error" if errors else "ok",
            "message": "; ".join(errors) if errors
                       else "Settings OK — %d channels in scope" % len(channels),
            "errors": errors,
            "warnings": warnings,
            "notes": notes,
            "diagnostics": {
                "fields_error": self._fields_error,
                "synced_groups": synced_n,
                "primary_options": len(primary_opts),
                "backup_options": len(backup_opts),
                "fuzzy_engine": FUZZ_ENGINE,
                "cleanup_without_match": bool(settings.get("cleanup_without_match")),
                "timezone": tz_name(local_tz()),
                "server_time": datetime.now(local_tz()).strftime("%Y-%m-%d %H:%M %Z"),
            },
        }

    # ══════════════════════════════════════════════════════════════
    # planning
    # ══════════════════════════════════════════════════════════════
    def _plan(self, settings, context):
        log = context["logger"]
        strip = bool(settings.get("strip_prefix", True))
        cleanup = bool(settings.get("cleanup_stale", True))
        cleanup_unmatched = bool(settings.get("cleanup_without_match", False))
        respect = bool(settings.get("respect_manual", True))
        fuzzy_on = bool(settings.get("fuzzy_enabled", True))
        threshold = _num(settings.get("fuzzy_threshold"))
        threshold = 85.0 if threshold is None else threshold
        margin = _num(settings.get("fuzzy_margin"))
        margin = 5.0 if margin is None else margin
        cap = int(_num(settings.get("fuzzy_max_candidates")) or 4000)

        pairs, map_notes = self._mapping(settings)

        per_primary = {}
        for p, b in pairs:
            per_primary.setdefault(p, [])
            if b not in per_primary[p]:
                per_primary[p].append(b)

        indexes, merged = {}, {}
        for p, backups in per_primary.items():
            exact, names, sources, gids = {}, {}, [], set()
            for b in backups:
                if b not in indexes:
                    indexes[b] = self._index_for(b, strip)
                idx = indexes[b]
                sources.append(idx)  # reference, never a copy of items
                gids.add(b)
                for k, sid in idx["exact"].items():
                    if k not in exact:
                        exact[k] = sid
                        names[k] = idx["names"][k]
            merged[p] = {"exact": exact, "names": names, "sources": sources, "gids": gids}

        backup_gids_all = set()
        for m in merged.values():
            backup_gids_all |= m["gids"]

        channels = self._channels(settings, set(per_primary.keys()))
        rows_by_ch = self._rows_by_channel([ch.id for ch in channels])

        plan, stale, skipped, nomatch, outcomes = [], [], [], [], {}
        total = len(channels)

        for i, ch in enumerate(channels, 1):
            if total > 40 and i % 25 == 0:
                try:
                    context["report_progress"](
                        min(95, int(i * 95 / total)), "planning %d/%d" % (i, total)
                    )
                except Exception:
                    pass

            scope = merged[ch.channel_group_id]
            rows = rows_by_ch.get(ch.id) or []
            base = {"channel": ch.name, "number": ch.channel_number}

            if not rows:
                reason = "no stream bound"
                skipped.append(dict(base, reason=reason))
                outcomes[ch.id] = dict(base, status="skipped", reason=reason, anchor=None)
                continue

            primaries = [r for r in rows if r.stream.channel_group_id not in backup_gids_all]
            if not primaries:
                reason = "no primary stream bound (only backup-group streams)"
                skipped.append(dict(base, reason=reason))
                outcomes[ch.id] = dict(base, status="skipped", reason=reason, anchor=None)
                continue

            anchor_row = primaries[0]
            anchor = anchor_row.stream

            if getattr(anchor, "is_stale", False):
                reason = "anchor stream is stale"
                skipped.append(dict(base, reason=reason, anchor=anchor.name))
                outcomes[ch.id] = dict(base, status="skipped", reason=reason, anchor=anchor.name)
                continue

            if respect and len(primaries) > 1:
                reason = "manual alternates present"
                skipped.append(dict(base, reason=reason, anchor=anchor.name))
                outcomes[ch.id] = dict(base, status="skipped", reason=reason, anchor=anchor.name)
                continue

            k = nkey(anchor.name, strip)
            cand = scope["exact"].get(k) if k else None
            cand_name = scope["names"].get(k) if k else None
            score = None
            runner_up = None

            if cand is None and fuzzy_on:
                cand, cand_name, score, runner_up = self._fuzzy_pick(
                    _clean(anchor.name, strip), scope["sources"], threshold, margin, cap
                )

            matched = cand is not None
            already = matched and any(r.stream_id == cand for r in rows)

            if not matched:
                nomatch.append(dict(base, anchor=anchor.name, runner_up=runner_up))
            elif not already:
                plan.append({
                    "channel": ch,
                    "stream_id": cand,
                    "name": cand_name,
                    "score": score,
                    "order": (rows[-1].order if rows else 0) + 1,
                })

            if cleanup and (matched or cleanup_unmatched):
                keep = {anchor.id}
                if cand is not None:
                    keep.add(cand)
                for r in rows:
                    if r.stream.channel_group_id in scope["gids"] and r.stream_id not in keep:
                        stale.append({
                            "channel": ch,
                            "row": r,
                            "unmatched": not matched,
                        })

            outcomes[ch.id] = dict(
                base,
                status="matched" if matched else "no_match",
                reason=None,
                anchor=anchor.name,
            )

        dupes = [d for m in merged.values() for d in self._index_dupes(m)]
        blind = sum(1 for s in stale if s.get("unmatched"))
        log.info(
            "plan: %d add, %d remove (%d without match), %d no-match, %d skipped, engine=%s",
            len(plan), len(stale), blind, len(nomatch), len(skipped), FUZZ_ENGINE,
        )
        return {
            "plan": plan, "stale": stale, "skipped": skipped, "nomatch": nomatch,
            "dupes": dupes, "outcomes": outcomes, "notes": map_notes,
        }

    @staticmethod
    def _index_dupes(merged_entry):
        out = []
        for idx in merged_entry["sources"]:
            out.extend(idx["dupes"])
        return out

    # ══════════════════════════════════════════════════════════════
    # execute
    # ══════════════════════════════════════════════════════════════
    def _execute(self, settings, context, write, event=False):
        data_dir = context["data_dir"]
        if event:
            with run_lock(data_dir, blocking=False) as got:
                if not got:
                    return {"status": "ok", "skipped": "another run is in progress"}
                return self._execute_locked(settings, context, write)
        with run_lock(data_dir, blocking=True) as got:
            if not got:
                return {"status": "error", "message": "could not acquire lock"}
            return self._execute_locked(settings, context, write)

    def _execute_locked(self, settings, context, write):
        from apps.channels.models import Channel, ChannelStream

        log = context["logger"]
        data_dir = context["data_dir"]
        stamp = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S-%f")

        result = self._plan(settings, context)
        plan, stale = result["plan"], result["stale"]
        skipped, nomatch = result["skipped"], result["nomatch"]
        blind = sum(1 for s in stale if s.get("unmatched"))

        csv_path, csv_error = self._write_csv(
            data_dir, "no-match-%s.csv" % stamp, nomatch
        )

        threshold_runs = int(_num(settings.get("alarm_after_runs")) or DEFAULT_ALARM_RUNS)
        alarms, new_state = self._state_preview(
            data_dir, result["outcomes"], max(1, threshold_runs)
        )

        report = {
            "generated": datetime.now(timezone.utc).isoformat(),
            "plugin_version": self.version,
            "engine": FUZZ_ENGINE,
            "cleanup_without_match": bool(settings.get("cleanup_without_match")),
            "would_add": [
                {
                    "channel": p["channel"].name,
                    "number": p["channel"].channel_number,
                    "add": p["name"],
                    "fuzzy_score": round(p["score"], 1) if p["score"] else None,
                }
                for p in plan
            ],
            "would_remove": [
                {
                    "channel": s["channel"].name,
                    "remove": s["row"].stream.name,
                    "without_match": bool(s.get("unmatched")),
                }
                for s in stale
            ],
            "no_match": nomatch,
            "skipped": skipped,
            "ambiguous_keys": result["dupes"],
            "notes": result["notes"],
            "counts": {
                "add": len(plan), "remove": len(stale),
                "remove_without_match": blind,
                "no_match": len(nomatch), "skipped": len(skipped),
            },
        }
        if csv_path:
            report["no_match_csv"] = csv_path
        if csv_error:
            report["no_match_csv_error"] = csv_error

        if not write:
            path = self._write_json(data_dir, REPORT, report)
            message = "Test: would add %d, remove %d (%d without match), %d no-match, %d skipped" % (
                len(plan), len(stale), blind, len(nomatch), len(skipped)
            )
            if alarms:
                message += "; %d would alarm" % len(alarms)
            if csv_error:
                message += "; CSV not written (%s)" % csv_error
            log.info("test run: %s -> %s", report["counts"], path)
            return {
                "status": "ok",
                "message": message,
                "preview": report["would_add"][:40],
                "would_remove": report["would_remove"][:40],
                "alarms": alarms,
                "report": path,
                "no_match_csv": csv_path,
                **report["counts"],
            }

        touched = {p["channel"].id: p["channel"] for p in plan}
        for s in stale:
            touched[s["channel"].id] = s["channel"]

        apply_profile = bool(settings.get("apply_stream_profile"))
        spid = str(settings.get("stream_profile_id") or "").strip()
        profile_channels = []
        if apply_profile and spid.isdigit():
            seen = set()
            for p in plan:
                ch = p["channel"]
                if ch.id not in seen:
                    seen.add(ch.id)
                    profile_channels.append(ch)

        snap_path = None
        if plan or stale or profile_channels:
            snap = {
                "taken": datetime.now(timezone.utc).isoformat(),
                "version": self.version,
                "channels": {},
                "profiles": {},
            }
            scope_ids = set(touched.keys())
            rows_now = self._rows_by_channel(scope_ids)
            for cid in scope_ids:
                snap["channels"][str(cid)] = [
                    {"stream_id": r.stream_id, "order": r.order}
                    for r in rows_now.get(cid, [])
                ]
                ch = touched[cid]
                snap["profiles"][str(cid)] = ch.stream_profile_id
            snap_path = self._write_snapshot(data_dir, snap)

        added = removed = 0
        failed = None
        try:
            with transaction.atomic():
                if plan:
                    ChannelStream.objects.bulk_create([
                        ChannelStream(
                            channel=p["channel"],
                            stream_id=p["stream_id"],
                            order=p["order"],
                        )
                        for p in plan
                    ])
                    added = len(plan)

                if stale:
                    ChannelStream.objects.filter(
                        id__in=[s["row"].id for s in stale]
                    ).delete()
                    removed = len(stale)

                if profile_channels and spid.isdigit():
                    for ch in profile_channels:
                        ch.stream_profile_id = int(spid)
                    Channel.objects.bulk_update(profile_channels, ["stream_profile"])

                if touched:
                    rows_after = (
                        ChannelStream.objects.filter(channel_id__in=list(touched.keys()))
                        .order_by("channel_id", "order", "id")
                    )
                    per = {}
                    for r in rows_after:
                        per.setdefault(r.channel_id, []).append(r)
                    dirty = []
                    for lst in per.values():
                        for i, r in enumerate(lst):
                            if r.order != i:
                                r.order = i
                                dirty.append(r)
                    if dirty:
                        ChannelStream.objects.bulk_update(dirty, ["order"])
        except Exception as exc:
            failed = "%s: %s" % (type(exc).__name__, exc)
            log.exception("pairing transaction failed")

        if failed:
            report["error"] = failed
            report["applied"] = {"added": 0, "removed": 0}
            path = self._write_json(data_dir, REPORT, report)
            return {
                "status": "error",
                "message": "Pairing failed, nothing committed: %s" % failed,
                "report": path,
            }

        self._state_write(data_dir, new_state)

        report["applied"] = {"added": added, "removed": removed, "removed_without_match": blind}
        report["alarms"] = alarms
        path = self._write_json(data_dir, REPORT, report)
        log.info(
            "paired: added=%d removed=%d blind=%d alarms=%d snapshot=%s report=%s",
            added, removed, blind, len(alarms), snap_path, path,
        )

        if not plan and not stale:
            status, message = "ok", "Nothing to do — every channel already matches its backup"
        else:
            status = "partial" if alarms else "ok"
            message = "Added %d, removed %d" % (added, removed)
            if blind:
                message += " (%d without a match)" % blind
            if alarms:
                message += "; %d alarm(s): %d consecutive unmatched runs" % (
                    len(alarms), threshold_runs
                )

        try:
            context["report_progress"](100, "done")
        except Exception:
            pass

        return {
            "status": status,
            "message": message,
            "added": added,
            "removed": removed,
            "removed_without_match": blind,
            "alarms": alarms,
            "snapshot": snap_path,
            "report": path,
            "no_match_csv": csv_path,
            "_dispatcharr": {"refresh": "ui"},
        }

    # ══════════════════════════════════════════════════════════════
    # alarm state
    # ══════════════════════════════════════════════════════════════
    @staticmethod
    def _load_state(data_dir):
        path = os.path.join(data_dir, STATE)
        if os.path.exists(path):
            try:
                with open(path, encoding="utf-8") as fh:
                    data = json.load(fh) or {}
                return (data.get("channels") or {})
            except Exception:
                pass
        return {}

    def _state_preview(self, data_dir, outcomes, threshold):
        """Compute counters and alarms. Nothing is persisted here."""
        prior = self._load_state(data_dir)
        current, alarms = {}, []

        for cid, o in outcomes.items():
            old = prior.get(str(cid)) or {}
            prev_runs = int(old.get("unmatched_runs") or 0)

            if o["status"] == "matched":
                runs = 0
            elif o["status"] == "no_match":
                runs = prev_runs + 1
            else:  # skipped: keep the counter, record why
                runs = prev_runs

            current[str(cid)] = {
                "anchor": o.get("anchor"),
                "status": o["status"],
                "reason": o.get("reason"),
                "unmatched_runs": runs,
            }
            if runs >= threshold:
                alarms.append({
                    "channel_id": cid,
                    "channel": o.get("channel"),
                    "number": o.get("number"),
                    "anchor": o.get("anchor"),
                    "status": o["status"],
                    "reason": o.get("reason"),
                    "unmatched_runs": runs,
                })
        return alarms, current

    def _state_write(self, data_dir, current):
        try:
            os.makedirs(data_dir, exist_ok=True)
            with open(os.path.join(data_dir, STATE), "w", encoding="utf-8") as fh:
                json.dump(
                    {
                        "version": self.version,
                        "updated": datetime.now(timezone.utc).isoformat(),
                        "channels": current,
                    },
                    fh, indent=1,
                )
        except OSError:
            pass

    # ══════════════════════════════════════════════════════════════
    # files
    # ══════════════════════════════════════════════════════════════
    @staticmethod
    def _write_json(data_dir, name, payload):
        os.makedirs(data_dir, exist_ok=True)
        path = os.path.join(data_dir, name)
        with open(path, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=1, default=str)
        return path

    @staticmethod
    def _write_csv(data_dir, name, rows):
        """Return (path, error). Never swallow the reason."""
        if not rows:
            return None, None
        os.makedirs(data_dir, exist_ok=True)
        path = os.path.join(data_dir, name)
        try:
            with open(path, "w", encoding="utf-8", newline="") as fh:
                w = csv.writer(fh)
                w.writerow([
                    "channel_number", "channel_name", "anchor_stream",
                    "runner_up_score", "runner_up_name",
                ])
                for r in rows:
                    ru = r.get("runner_up") or {}
                    w.writerow([
                        r.get("number"), r.get("channel"), r.get("anchor"),
                        ru.get("score"), ru.get("name"),
                    ])
        except OSError as exc:
            return None, str(exc)
        return path, None

    def _write_snapshot(self, data_dir, snap):
        os.makedirs(data_dir, exist_ok=True)
        stamp = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S-%f")
        stamped = os.path.join(data_dir, "snapshot-%s.json" % stamp)
        latest = os.path.join(data_dir, SNAP)
        prev = os.path.join(data_dir, PREV)

        with open(stamped, "w", encoding="utf-8") as fh:
            json.dump(snap, fh, indent=1, default=str)
        if os.path.exists(latest):
            os.replace(latest, prev)
        os.replace(stamped, latest)

        try:
            history = sorted(
                f for f in os.listdir(data_dir)
                if f.startswith("snapshot-") and f.endswith(".json")
                and f not in (SNAP, PREV)
            )
            for old in history[:-10]:
                os.remove(os.path.join(data_dir, old))
        except OSError:
            pass
        return latest

    # ══════════════════════════════════════════════════════════════
    # restore
    # ══════════════════════════════════════════════════════════════
    def _restore(self, settings, context):
        from apps.channels.models import Channel, ChannelStream, Stream

        log = context["logger"]
        data_dir = context["data_dir"]

        choice = str(settings.get("snapshot_choice") or "").strip()
        if choice == "__prev__":
            name = PREV
        elif choice:
            name = os.path.basename(choice)
            if not (name.startswith("snapshot-") and name.endswith(".json")):
                return {"status": "error", "message": "invalid snapshot selection %r" % choice}
        else:
            name = SNAP

        path = os.path.join(data_dir, name)
        if not os.path.exists(path):
            return {"status": "error", "message": "snapshot not found: %s" % name}

        try:
            with open(path, encoding="utf-8") as fh:
                snap = json.load(fh)
        except Exception as exc:
            return {"status": "error", "message": "snapshot unreadable: %s" % exc}

        chans = snap.get("channels") or {}
        if not chans:
            return {"status": "error", "message": "snapshot %s has no channels" % name}

        try:
            cid_map = {int(k): v for k, v in chans.items()}
        except (TypeError, ValueError):
            return {"status": "error", "message": "snapshot %s has malformed channel ids" % name}

        wanted_streams = {
            r.get("stream_id")
            for rows in cid_map.values()
            for r in rows
            if r.get("stream_id") is not None
        }
        live_channels = set(
            Channel.objects.filter(id__in=list(cid_map.keys())).values_list("id", flat=True)
        )
        live_streams = set(
            Stream.objects.filter(id__in=list(wanted_streams)).values_list("id", flat=True)
        )

        restored = 0
        dropped_channels = 0
        dropped_rows = 0
        profiles = snap.get("profiles") or {}

        try:
            with transaction.atomic():
                for cid, rows in cid_map.items():
                    if cid not in live_channels:
                        dropped_channels += 1
                        continue
                    ChannelStream.objects.filter(channel_id=cid).delete()
                    keep = [
                        ChannelStream(
                            channel_id=cid,
                            stream_id=r["stream_id"],
                            order=r.get("order", i),
                        )
                        for i, r in enumerate(
                            sorted(rows, key=lambda r: (r.get("order", 0), r.get("stream_id", 0)))
                        )
                        if r.get("stream_id") in live_streams
                    ]
                    dropped_rows += len(rows) - len(keep)
                    if keep:
                        ChannelStream.objects.bulk_create(keep)
                    restored += 1

                by_profile = {}
                for cid_s, pid in profiles.items():
                    try:
                        cid = int(cid_s)
                    except (TypeError, ValueError):
                        continue
                    if cid not in live_channels:
                        continue
                    key = int(pid) if pid is not None else None
                    by_profile.setdefault(key, []).append(cid)
                for pid, cids in by_profile.items():
                    Channel.objects.filter(id__in=cids).update(stream_profile_id=pid)
        except Exception as exc:
            log.exception("restore failed")
            return {
                "status": "error",
                "message": "Restore failed, nothing committed: %s: %s"
                           % (type(exc).__name__, exc),
            }

        message = "Restored %d channels from %s (%s)" % (
            restored, name, snap.get("taken")
        )
        if dropped_rows:
            message += "; skipped %d rows for deleted streams" % dropped_rows
        if dropped_channels:
            message += "; skipped %d deleted channels" % dropped_channels
        if profiles:
            message += "; stream profiles reverted"

        log.info("restore: %s", message)
        return {
            "status": "ok",
            "message": message,
            "restored": restored,
            "dropped_rows": dropped_rows,
            "dropped_channels": dropped_channels,
            "profiles_restored": bool(profiles),
            "_dispatcharr": {"refresh": "ui"},
        }
