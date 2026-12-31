module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.TickSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Kit.Soundness
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Expand
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound

/-!
# Prediction and the bottom tick contract

We finish the tick compilation. For continuous prediction, by the
sensitivity bounds it suffices to individually predict *at* points given
as exact inputs (in the parallel computation sense). Lengths and slot
addresses are themselves low-cost. The main high-precision approximation
needed in our calculations is for the level signal. We get this through
reset-core prediction. This already allows access to the nominal comparison
error. It also allows access to any point along the trail: in particular
to enter the packet post-block we need that signal. There the block input
is approximate, and already above NC cost; we use stability, together with
block access working at its own cost mode.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Kit

open Filter NC Mask Two Final
open CC (Packet)
open scoped FastNormed FastCore

variable {D : Dim}

open Metric

variable (B : Kit D)

abbrev beat := B.k.lo 28000
abbrev mode := Mode.rate B.beat
abbrev precision := B.k.hi 28000
abbrev high := B.k.hi 28500
abbrev ε (i : Row D) := P i (-B.high)
abbrev goal (i : Row D) := P i (-(B.precision + 1 + 1))

/-! ## Families of digital inputs -/

abbrev Operands (D : Dim) := Setting D × State

abbrev ok := Tick.Valid B.k B.S B.M

variable {α : Type} (C : Ctx α) (w : α → Operands D)

abbrev row (a : α) : Row D := (C.n a, (w a).1)

structure Batch : Prop where
  valid : B.Valid
  large : Tendsto C.n C.l atTop
  run : Runs .nc C w
  ok : ∀ᶠ a in C.l, B.ok (C.n a) (w a)

variable {B C w}

namespace Batch

variable (H : Batch B C w)
include H

theorem on (s : Set α) : Batch B (C.on s) w :=
  ⟨H.valid, H.large.mono_left inf_le_left, H.run.on s, H.ok.filter_mono inf_le_left⟩

theorem ext_row : Ext B.ctx C (row C w) :=
  Setting.ext_ctx H.large H.run.fst (H.ok.mono fun _ h => h.1)

theorem here : ∀ᶠ a in C.l, B.Here (row C w a) :=
  H.ext_row.tendsto.eventually H.valid.here

theorem state : ∀ᶠ a in C.l, (B.M (row C w a)).Valid (w a).2 :=
  H.ok.mono fun _ h => h.2

theorem ext_priv : Ext (Priv.ctx B.S B.k) C (fun a => B.p (row C w a)) :=
  (Priv.fromSetting ..).trans H.ext_row

theorem priv : Runs .nc C (fun a => B.p (row C w a)) :=
  (Priv.runs_self ..).lift H.ext_priv

theorem path (post) :
    Macro.RunsPath B.mode C (fun a => B.path (row C w a) post (w a).2) :=
  (H.valid.runsPath H.ext_row post H.run.snd H.state).mono
    (show B.k.lo 31600 ≤ B.beat by cost)

/-! ## Slot access -/

theorem slots (post) : Runs .nc C (fun a => B.slots (row C w a) post) := by
  refine (H.path post).len.congr ?_
  filter_upwards [H.here, H.state] with _ g h
  exact g.path_len h post

theorem rlen : Runs .nc C (fun a => B.rlen (row C w a)) :=
  H.valid.plan.length.lift H.ext_priv

theorem len : Runs .nc C (fun a => (B.trail (row C w a) (w a).2).len) := by
  refine ((H.slots false).add (H.rlen.add (H.slots true))).congr ?_
  filter_upwards [H.here, H.state] with _ g h
  exact (g.trail_len h).symm

theorem cut {j} (hj : Runs .nc C j) : Runs .nc C (fun a => B.cut (row C w a) (j a)) := by
  have hs := H.slots false
  have hr := H.rlen
  unfold Kit.cut
  nc

theorem raw_tag (z) {m} (hm : Runs .nc C m)
    (hv : ∀ᶠ a in C.l, m a < B.len (row C w a) z) :
    Runs B.mode C (fun a => (B.raw (row C w a) z (w a).2).tag (m a)) := by
  cases z with
  | none =>
    refine (H.valid.plan.predict.trail.tag H.large (H.priv.pair hm) ?_).rate_mono (by cost)
    filter_upwards [H.here, hv] with _ g h
    exact ⟨g.rv, h, rfl⟩
  | some post =>
    refine Bridge.access_tag B.l true (H.path post) hm ?_
    filter_upwards [H.here, H.state, hv] with _ g h hv
    rw [g.path_len h]
    exact hv

theorem tag {j} (hj : Runs .nc C j)
    (hv : ∀ᶠ a in C.l, j a < (B.trail (row C w a) (w a).2).len) :
    Runs B.mode C (fun a => (B.trail (row C w a) (w a).2).tag (j a)) := by
  have hc := H.cut hj
  refine hc.fst.up.finite_cases fun z =>
    ((H.on _).raw_tag z (hc.snd.on _) ?_).congr ?_
  · refine C.eventually_on.mpr ?_
    filter_upwards [H.here, H.state, hv] with a g h h' e
    rw [g.trail_len h] at h'
    exact cut_slot (Prod.ext e rfl) h'
  · refine C.eventually_on.mpr ?_
    filter_upwards [H.here, H.state] with a g h e
    exact (g.tag h (Prod.ext e rfl)).symm

/-! ## High-accuracy proxies -/

omit H in
theorem runs_h (B : Kit D) (C : Ctx α) (w : α → Operands D) :
    RunsQ .nc C (fun a => B.h (row C w a)) := by
  change RunsQ _ _ (fun a => ((2 : ℝ) ^ ⌈B.k.A * C.n a⌉₊)⁻¹)
  nc

theorem value : RunsR .nc C (fun a => B.value (row C w a) (w a).2) :=
  H.valid.packet.runs_value .n .self H.run.snd

theorem offset : RunsR .nc C (fun a => B.offset (row C w a) (B.value (row C w a) (w a).2)) := by
  have hl : RunsQ .nc C (fun a => B.k.live (C.n a)) := by
    unfold Knobs.live grain
    nc
  have hf : RunsR .nc C (fun _ => first D) :=
    (RunsR.one.single 0).pair .zero
  exact (hl.runsR.mul H.value).smul hf

theorem turn : RunsR B.mode C (fun a => B.turn (row C w a)) := by
  have ht : Runs B.mode C (fun a => B.laps (row C w a)) := by
    refine (H.valid.plan.predict.laps H.large H.priv ?_).rate_mono (by cost)
    exact H.here.mono fun _ g => ⟨g.rv, rfl⟩
  unfold Kit.turn totalYaw
  nc

theorem send {x} (hx : RunsR .nc C x) :
    RunsR .nc C (fun a => B.send (row C w a) (B.value (row C w a) (w a).2) (x a)) :=
  hx.fst.pair (hx.snd.add H.offset)

end Batch

/-! ## Prediction of the level signal -/

variable (B C w)

/-- Proxy available as a numerical input for further calculations.
The error `ε` here is the reset-level precision. -/
def Proxy (y : α → Reading D.d) : Prop :=
  ∃ z, RunsR B.mode C z ∧
    ∀ᶠ a in C.l, dist (y a) (z a) ≤ B.ε (row C w a)

abbrev Aim (y : α → Reading D.d) :=
  Approx B.mode C (B.precision + 1) y

abbrev sendValue (i : Row D) (s) := B.send i (B.value i s)
abbrev signalValue (i : Row D) (s) := B.signal i (B.value i s)

variable {B C w}

theorem proxy_of_approx {y} (hy : Approx (.rate (B.k.lo 28500)) C B.high y) :
    B.Proxy C w y := by
  obtain ⟨_, hz, h⟩ := hy
  exact ⟨_, RunsR.unword (hz.rate_mono (by cost)), h⟩

namespace Batch

variable (H : Batch B C w)
include H

/-- Last step: we only need approximation with the relaxed accuracy. -/
theorem finish {y z} (hz : RunsR B.mode C z)
    (hd : ∀ᶠ a in C.l, dist (y a) (z a) ≤ B.goal (row C w a)) :
    B.Aim C y :=
  (hz.approx _).of_dist H.large (hd.mono fun _ h => (dist_comm ..).trans_le h)

/-- Ready to use the reset estimate. -/
theorem core {x} (hx : RunsR .nc C x)
    (hs : ∀ᶠ a in C.l,
      x a ∈ ResetPlan.domain B.l B.k (C.n a) (B.p (row C w a))) :
    B.Proxy C w (fun a => B.core (row C w a) (x a)) := by
  refine proxy_of_approx (H.valid.plan.predict.core.approx _ (by cost) le_rfl H.large
    H.priv (hx.approx _) ?_)
  filter_upwards [H.here, hs] with _ g h
  exact ⟨g.rv, h, rfl⟩

theorem signal {x} (hx : RunsR .nc C x)
    (hs : ∀ᶠ a in C.l, B.CanSend (row C w a) (w a).2 (x a)) :
    B.Proxy C w (fun a => B.signalValue (row C w a) (w a).2 (x a)) := by
  obtain ⟨z, hz, hd⟩ := H.core (H.send hx) (hs.mono fun _ h => h.domain)
  refine ⟨_, (hz.fst.sub H.offset.up).pair hz.snd, ?_⟩
  filter_upwards [hd] with a h
  rw [signalValue, Kit.signal, receive, Prod.dist_eq, dist_sub_right]
  exact (Prod.dist_eq ..).symm.trans_le h

/-! ## Comparison-error access -/

theorem convert {x z} (hx : RunsR .nc C x) (hz : RunsR B.mode C z)
    (hp : ∀ᶠ a in C.l, dist (x a).1 B.l.ref ≤ B.l.rad / 2) :
    RunsR B.mode C (fun a => B.converted (row C w a) (x a) (z a)) := by
  have hs := runs_scale H.valid.lab H.large hx.fst hp
  have hj := runs_sj H.valid.lab H.large hx.fst hp
  have hh := runs_h B C w
  have hd := (runs_pau (hh.runsR.smul hx.snd)).up.sub (runs_pau hz.fst)
  have hk := (hz.snd.fst.add (hs.up.mul hd)).add (H.turn.mul hx.fst.fst.up)
  have hy := (hz.snd.snd.sub (hj.up.mul hd)).sub H.turn
  exact (hh.inv.runsR.up.smul hz.fst).pair (hk.pair hy)

theorem cmp {x} (hx : RunsR .nc C x)
    (hv : ∀ᶠ a in C.l, B.Halo (row C w a) (x a)) :
    B.Aim C (fun a => B.cmpValue (row C w a) (w a).2 (x a)) := by
  have hl : RunsR .nc C (fun a => B.intoLevel (row C w a) (x a)) :=
    hx.fst.pair ((runs_h B C w).runsR.smul hx.snd)
  have hs := (H.here.and hv).mono fun a h => h.1.canSend (w a).2 h.2
  obtain ⟨_, hz, hd⟩ := H.signal hl hs
  refine H.finish (H.convert hx hz (hs.mono fun _ h => h.inner)) ?_
  filter_upwards [H.here, hv, hd] with _ g h hd
  refine ((g.cmp_noise _ h (hd.trans (by spend g))).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))).trans ?_
  spend g

end Batch

/-! ## Inside the trail

Within the widened tick domain, use the slot cut to choose a zone. We'll
predict the internal sample, using the formula
`(0,wire.2) + raw readout at (p,wire.1)`.

The wire in the middle zone is just the send displacement and a bias.
Here we query the reset trail, with exact inputs.

The wire entering the post-block needs the level signal, so it's itself
approximated. We access the raw readout at a nearby point. We do the
pre-block analogously (though it's simpler).

Below the proxy precision `ε` is available for the wire. When passing
through the block, we just estimate to goal precision.
-/

variable (B) (i : Row D)

abbrev wider := ball (B.o i) (B.wide i)

abbrev pieceValue (s z m) := B.sample i z s m (B.value i s)
abbrev wireValue (s z) := B.wire i z (B.value i s)
abbrev readRaw (s z m) := readout (B.g i) ((B.raw i z s).loc m)

/-- Would-be sample for given wire readout. -/
def reply (s z m) (x : Loc D.d) (r : Reading D.d) :=
  (0, r.2) + B.readRaw i s z m (x.1, r.1)

theorem piece_eq (s z m x) :
    B.pieceValue i s z m x = B.reply i s z m x (B.wireValue i s z x) := rfl

namespace Here

variable {B i} (g : B.Here i) (s : State) {x} (hx : x ∈ B.wider i)
include g hx

theorem trial_send : B.CanSend i s x :=
  (g.standard s).canSend g hx

theorem reset_piece (m) :
    B.pieceValue i s none m x =
      (0, B.driftVals i false x.1) +
        B.readRaw i s none m (B.sendValue i s x) := by
  have hw : B.wireValue i s none x =
      ((B.sendValue i s x).2, B.driftVals i false x.1) :=
    (g.enter_reads _ _ (g.trial_send s hx).inner).eq
  rw [piece_eq, hw]
  rfl

theorem pre_wire :
    B.wireValue i s (some false) x = (x.2, 0) :=
  (g.pre_reads (v := B.value i s) (g.trial_send s hx).inner).eq

theorem post_wire :
    B.wireValue i s (some true) x =
      ((B.signalValue i s x).1, (B.signalValue i s x).2 - B.driftVals i true x.1) :=
  (g.post_reads (g.trial_send s hx).inner ((g.standard s).level_signal g hx)).eq

variable {s}

theorem reply_error (hs : (B.M i).Valid s) {post m}
    (hm : m ≤ B.len i (some post)) {r}
    (hr : dist (B.wireValue i s (some post) x) r ≤ B.ε i) :
    dist (B.pieceValue i s (some post) m x) (B.reply i s (some post) m x r) ≤ B.goal i := by
  let y := B.port i (some post) (B.value i s) x
  let z := (x.1, r.1)
  rw [Prod.dist_eq, max_le_iff] at hr
  have hd : dist y z ≤ B.ε i := by
    rw [Prod.dist_eq, show y.1 = z.1 from rfl, dist_self]
    exact max_le (by positivity) hr.1
  have hy : dist y (B.o i) ≤ B.X i (-0.9555) :=
    (dist_eq_norm ..).trans_le (((g.standard s).port_pad g (some post)).bound _ hx)
  have hb : B.ε i + B.X i (-0.9555) ≤ B.alley i / 2 := by
    power_bound g.hb
    · positivity
    · cost
  have hy' : y ∈ closedBall (B.o i) (B.alley i / 2) :=
    mem_closedBall.mpr (hy.trans ((le_add_of_nonneg_left (by positivity)).trans hb))
  have hz' : z ∈ closedBall (B.o i) (B.alley i / 2) :=
    mem_closedBall.mpr ((dist_triangle ..).trans ((add_le_add
      ((dist_comm ..).trans_le hd) hy).trans hb))
  have ha : ABound (B.alley i) (B.readRaw i s (some post) m) (B.o i) (B.b i 30100) :=
    ((g.raw_on hs (some post)).control m (by rwa [g.len_eq hs])).bound
  have hl := ha.lip (half_lt_self (by positivity)) hy' hz'
  rw [sub_half] at hl
  rw [piece_eq, reply, reply]
  refine ((dist_add_add_le ..).trans (add_le_add
    (show _ ≤ B.ε i from ?_) (hl.trans (mul_le_mul_of_nonneg_left hd (by positivity))))).trans ?_
  · rw [Prod.dist_eq, dist_self]
    exact max_le (by positivity) hr.2
  · power_bound g.hb
    · positivity
    · cost

end Here

namespace Batch

variable {B} (H : Batch B C w)
    {x} (hx : RunsR .nc C x)
    (hv : ∀ᶠ a in C.l, x a ∈ B.wider (row C w a))
include H hv

theorem canSend :
    ∀ᶠ a in C.l, B.CanSend (row C w a) (w a).2 (x a) :=
  (H.here.and hv).mono fun _ h => h.1.trial_send _ h.2

include hx

theorem drift (post) : RunsR .nc C (fun a => B.driftVals (row C w a) post (x a).1) := by
  have hp := (H.canSend hv).mono fun _ h => h.inner
  have hs := runs_signed true (H.slots post)
  exact (hs.mul (runs_bias H.valid.lab H.large hx.fst hp)).pair
    (hs.mul (runs_bj H.valid.lab H.large hx.fst hp)).neg

theorem wire (post) :
    B.Proxy C w (fun a => B.wireValue (row C w a) (w a).2 (some post) (x a)) := by
  cases post
  · refine ⟨_, hx.snd.up.pair .zero, ?_⟩
    filter_upwards [H.here, hv] with _ g h
    rw [g.pre_wire _ h, dist_self]
    positivity
  obtain ⟨z, hz, hd⟩ := H.signal hx (H.canSend hv)
  refine ⟨_, hz.fst.pair (hz.snd.sub (H.drift hx hv true).up), ?_⟩
  filter_upwards [H.here, hv, hd] with _ g h hd
  rw [g.post_wire _ h, Prod.dist_eq, dist_sub_right]
  exact (Prod.dist_eq ..).symm.trans_le hd

theorem piece (z) {m} (hm : Runs .nc C m)
    (hl : ∀ᶠ a in C.l, m a ≤ B.len (row C w a) z) :
    B.Aim C (fun a => B.pieceValue (row C w a) (w a).2 z (m a) (x a)) := by
  have hs := H.canSend hv
  cases z with
  | none =>
    have hr : B.Proxy C w (fun a => B.readRaw (row C w a) (w a).2 none (m a)
        (B.sendValue (row C w a) (w a).2 (x a))) := by
      refine proxy_of_approx (H.valid.plan.predict.trail.loc.approx _ (by cost) le_rfl H.large
        (H.priv.pair hm) ((H.send hx).approx _) ?_)
      filter_upwards [H.here, hl, hs] with _ g hl hs
      exact ⟨g.rv, hl, hs.domain, rfl⟩
    obtain ⟨_, hr, hd⟩ := hr
    refine H.finish ((RunsR.zero.pair (H.drift hx hv false).up).add hr) ?_
    filter_upwards [H.here, hv, hd] with _ g h hd
    rw [g.reset_piece _ h, dist_add_left]
    exact hd.trans (by spend g)
  | some post =>
    obtain ⟨r, hr, hd⟩ := H.wire hx hv post
    have hu : RunsR B.mode C (fun a =>
        B.readRaw (row C w a) (w a).2 (some post) (m a) ((x a).1, (r a).1)) := by
      refine Bridge.access B.he H.valid.lab true H.large (H.path post) hm
        (hx.fst.up.pair hr.fst) ?_
      filter_upwards [H.here, H.state, hl, hs] with _ g h hl hs
      refine ⟨?_, hs.inner, _, _, g.window h post⟩
      rw [g.path_len h]
      exact hl
    have hz : RunsR B.mode C
        (fun a => B.reply (row C w a) (w a).2 (some post) (m a) (x a) (r a)) :=
      (RunsR.zero.pair hr.snd).add hu
    refine H.finish hz ?_
    filter_upwards [H.here, H.state, hv, hl, hd] with _ g h hv hl hd
    exact g.reply_error hv h hl hd

end Batch

/-! ## Trail access -/

abbrev trailValue (s j) := readout (B.g i) ((B.trail i s).loc j)

namespace Here

variable {B i} (g : B.Here i) {s} (hs : (B.M i).Valid s) {j} (hj : j ≤ (B.trail i s).len)
include g hs hj

theorem trail_eq_piece {z m} (hc : B.cut i j = (z, m)) {x} (hx : x ∈ B.wider i) :
    B.trailValue i s j x = B.pieceValue i s z m x := by
  rw [g.trail_len hs] at hj
  rw [trailValue, g.loc hs hc]
  exact g.piece_readout hs (cut_end hc hj) hx

theorem trail_lip {x x'} (hx : x ∈ closedBall (B.o i) (radius B.k i.1))
    (hd : dist x x' ≤ P i (-100)) :
    ‖B.trailValue i s j x‖ ≤ P i 100 ∧ x' ∈ B.wider i ∧
    dist (B.trailValue i s j x) (B.trailValue i s j x') ≤ P i (100 - 1) * dist x x' := by
  have h : ABound (B.wide i) (B.trailValue i s j) (B.o i) (P i B.k.tiny) :=
    ((g.trail_on hs).control j hj).bound
  have hb : P i (-100) + radius B.k i.1 ≤ B.wide i / 2 := by
    unfold radius
    power_bound g.hb
    · positivity
    · cost
  have hx := mem_closedBall.mp hx
  have u := hx.trans ((le_add_of_nonneg_left (by positivity)).trans hb)
  have v := ((dist_triangle ..).trans (add_le_add ((dist_comm ..).trans_le hd) hx)).trans hb
  have hs : B.wide i / 2 < B.wide i := half_lt_self (by positivity)
  refine ⟨(h.bound _ (mem_ball.mpr (u.trans_lt hs))).trans (by spend g),
    mem_ball.mpr (v.trans_lt hs),
    (h.lip hs (mem_closedBall.mpr u) (mem_closedBall.mpr v)).trans
      (mul_le_mul_of_nonneg_right ?_ dist_nonneg)⟩
  rw [sub_half]
  power_bound g.hb
  · positivity
  · cost

end Here

variable {B}

private theorem approx_cases {I E : Type} [Finite I] [Encode I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {m} {p : ℝ} {x : α → I} {y : α → E} (hx : Runs m C x)
    (hy : ∀ i, Approx m (C.on {a | x a = i}) p y) : Approx m C p y := by
  choose z hz he using hy
  refine ⟨fun a => z (x a) a, hx.finite_cases (fun i => (hz i).congr ?_), ?_⟩
  · refine C.eventually_on.mpr (Eventually.of_forall fun a h => ?_)
    rw [show x a = i from h]
  · exact (eventually_all.mpr (fun i => C.eventually_on.mp (he i))).mono
      fun a h => h _ rfl

theorem Batch.trail (H : Batch B C w)
    {x} (hx : RunsR .nc C x)
    (hv : ∀ᶠ a in C.l, x a ∈ B.wider (row C w a))
    {j} (hj : Runs .nc C j)
    (hl : ∀ᶠ a in C.l, j a ≤ (B.trail (row C w a) (w a).2).len) :
    B.Aim C (fun a => B.trailValue (row C w a) (w a).2 (j a) (x a)) := by
  have hc := H.cut hj
  refine approx_cases hc.fst.up fun z => Approx.congr
    ((H.on _).piece (hx.on _) (hv.filter_mono inf_le_left) z (hc.snd.on _) ?_) ?_
  · refine C.eventually_on.mpr ?_
    filter_upwards [H.here, H.state, hl] with a g h h' e
    rw [g.trail_len h] at h'
    exact cut_end (Prod.ext e rfl) h'
  · refine C.eventually_on.mpr ?_
    filter_upwards [H.here, H.state, hl, hv] with a g h h' hv e
    exact (g.trail_eq_piece h h' (Prod.ext e rfl) hv).symm

/-! ## Predictor predicates -/

namespace Valid

variable (H : B.Valid)
include H

theorem trail_exact : PredictExact B.beat (B.precision + 1)
    (fun n (u : Operands D × ℕ) x y =>
      let i := (n, u.1.1)
      B.ok n u.1 ∧ u.2 ≤ (B.trail i u.1.2).len ∧ x ∈ B.wider i ∧
      y = B.trailValue i u.1.2 u.2 x) := by
  intro _ C u _ _ ht hu hx hv
  have b : Batch B C (fun a => (u a).1) := ⟨H, ht, hu.fst, hv.mono fun _ h => h.1⟩
  exact (b.trail hx (hv.mono fun _ h => h.2.2.1) hu.snd
    (hv.mono fun _ h => h.2.1)).congr (hv.mono fun _ h => h.2.2.2.symm)

theorem cmp_exact : PredictExact B.beat (B.precision + 1)
    (fun n w x y =>
      B.ok n w ∧ B.Halo (n, w.1) x ∧ y = B.cmpValue (n, w.1) w.2 x) := by
  intro _ C w _ _ ht hw hx hv
  have b : Batch B C w := ⟨H, ht, hw, hv.mono fun _ h => h.1⟩
  exact (b.cmp hx (hv.mono fun _ h => h.2.1)).congr (hv.mono fun _ h => h.2.2.symm)

theorem predicts : Predicts B.l B.k B.S B.M B.tick B.beat B.precision := by
  have ev := Setting.eventually_ctx.mp H.here
  refine ⟨⟨?_, ?_, predict_of_lipschitz H.trail_exact ?_ ?_⟩,
    predict_of_lipschitz H.cmp_exact ?_ ?_⟩
  · intro _ C w _ ht hw hv
    have b : Batch B C w := ⟨H, ht, hw, hv.mono fun _ h => h.1⟩
    exact b.len.up.congr (hv.mono fun _ h => h.2.symm)
  · intro _ C u _ ht hu hv
    have b : Batch B C (fun a => (u a).1) := ⟨H, ht, hu.fst, hv.mono fun _ h => h.1⟩
    exact (b.tag hu.snd (hv.mono fun _ h => h.2.1)).congr (hv.mono fun _ h => h.2.2.symm)
  · filter_upwards [ev]
    rintro _ hh ⟨w, j⟩ x _ ⟨hw, hj, hx, rfl⟩
    exact ((hh _ hw.1).trail_lip hw.2 hj hx (x' := x) (by rw [dist_self]; positivity)).1
  · filter_upwards [ev]
    rintro _ hh ⟨w, j⟩ x _ x' ⟨hw, hj, hx, rfl⟩ hd
    obtain ⟨-, hmem, hl⟩ := (hh _ hw.1).trail_lip hw.2 hj hx hd
    exact ⟨_, ⟨hw, hj, hmem, rfl⟩, hl⟩
  · filter_upwards [ev]
    rintro _ hh w x _ ⟨hw, hx, rfl⟩
    exact (hh _ hw.1).cmp_bound hx w.2
  · filter_upwards [ev]
    rintro _ hh w x _ x' ⟨hw, hx, rfl⟩ hd
    exact ⟨_, ⟨hw, ⟨x, hx, hd⟩, rfl⟩, (hh _ hw.1).cmp_lip hx w.2 hd⟩

theorem solve : B.Solvable :=
  ⟨B.tick, ⟨H.here.mono (fun _ g => g.sound), H.predicts⟩, B.hatches⟩

end Valid
end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick.Kit

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick

public theorem contract : CalibrationTheorem → Contract :=
  Kit.compile fun _ h => h.solve

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Tick
