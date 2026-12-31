module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Sweep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooting.PathWayLong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFlightAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseReverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flight.PathGout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact

/-!
# Runway geometry

Runways for the optical launch estimates in PRS III.D, in a course
geometry. Chords are cut shortly after entering the outer rim on
the reader side. We can handle physical emitters and the emitter
seen at very large delays (after recentering).

Here we prepare incidence and regularity lemmas; in particular
control of the reader fan on the full chord, also in families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Stab.Port Ultra _root_.Filter _root_.Set MeasureTheory
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Stab.Port.Control (Desk)
open Cyl Flight

section

variable (g : Met) (a : Node)

def roll (l : V 3) : Sky := a.spot g (desk l)

def stamp (l : V 3) : ℝ := a.stamp g (l 0)

def echoAmp (y : V 4) := receive g (sweep g a y)

def charge (y : V 4) := send g (stamp g a (sp y)) (sweep g a y)

/-- Time of a rim crossing. Defined via finding the offset for the
latest crossing of a given radius. -/
def ringAt (u : Sky) (r : ℝ) : ℝ :=
  u.t + Classical.epsilon fun s ↦ IsGreatest
    {x | rad (sp (u.atTime g (u.t + x)).1) = r} s

def passAt (l : V 3) := ringAt g (roll g a l)

def edge := passAt g a 0 0.135
def low := passAt g a 0 0.134
def high := passAt g a 0 0.13

/-- Data for the kick seen by `b` if there is a contact at `t`. -/
def stat (b : Node) (t : ℝ) : Stats where
  G := g (Shooting.map g b (axis t))
  p := (sweep g b (axis t)).2
  J := fderiv ℝ (Shooting.map g b) (axis t)
  q := (sweep g a (axis t)).2
  I := fderiv ℝ (Shooting.map g a) (axis t)
  offset := a.time - t

/-- Reader fan, cutting in between rim times `low`, `high`. -/
def listen (χ : ℝ → ℝ) : Fan where
  lo := low g a
  hi := high g a
  stop := stamp g a
  x := Shooting.map g a
  time_x _ := rfl
  amp y := χ (y 0) • echoAmp g a y

@[simp] lemma stamp_zero : stamp g a 0 = a.time := by simp [stamp]

lemma stamp_eq (l : V 3) : stamp g a l = (roll g a l).t := rfl

lemma sweep_tx (t : ℝ) (l : V 3) :
    sweep g a (tx t l) = (roll g a l).atTime g t := by
  simp [sweep, sky, roll]

lemma sweep_sky (t : ℝ) (m : Desk) :
    sweep g a (tx t (desk.symm m)) = sky g a m t := by simp [sweep]

end

lemma time_shift (a : Node) (τ : ℝ) : (a.shift τ).time = a.time + τ := rfl

def Period (g : Met) (τ : ℝ) : Prop := Function.Periodic g (axis τ)

namespace Period

variable {g : Met} {τ : ℝ} (h : Period g τ)
include h

lemma apply (x : V 4) : g (x + axis τ) = g x := h x

lemma ray_eq (s : ℝ) (e : Phase) (t : ℝ) : ray g (s + τ) e (t + τ) = ray g s e t := by
  rw [← ray_shift, show Bichar.shift τ g = g from funext h]

lemma move (u : Sky) (t : ℝ) :
    (u.shift τ).atTime g (t + τ) = (u.atTime g t).shift τ := by
  have he : (u.shift τ).phase = u.phase := by simp [Sky.phase, Sky.shift, sp_add]
  unfold Sky.atTime
  rw [he, show (u.shift τ).t = u.t + τ from rfl, h.ray_eq]
  simp [Sky.shift, Sky.ofPhase, tx_shift]

lemma ringAt_eq (u : Sky) (r : ℝ) :
    ringAt g (u.shift τ) r = ringAt g u r + τ := by
  have he (x) : sp ((u.shift τ).atTime g ((u.shift τ).t + x)).1 =
      sp (u.atTime g (u.t + x)).1 := by
    rw [show (u.shift τ).t = u.t + τ from rfl, add_right_comm, h.move]
    simp [Sky.shift, sp_add]
  unfold ringAt
  simp_rw [he]
  exact add_right_comm u.t _ _

variable [Node.Theory] (a : Node)

lemma roll_eq (l : V 3) : roll g (a.shift τ) l = (roll g a l).shift τ :=
  (Node.Theory.echo h a).spot_eq _

lemma stamp_shift (l : V 3) : stamp g (a.shift τ) l = stamp g a l + τ :=
  (Node.Theory.echo h a).stamp_eq _

lemma pass_shift (l r) : passAt g (a.shift τ) l r = passAt g a l r + τ := by
  rw [passAt, h.roll_eq, h.ringAt_eq]; rfl

lemma low_shift : low g (a.shift τ) = low g a + τ := h.pass_shift a 0 _

lemma high_shift : high g (a.shift τ) = high g a + τ := h.pass_shift a 0 _

lemma sweep_shift (y : V 4) :
    sweep g (a.shift τ) (y + axis τ) = (sweep g a y).shift τ := by
  rw [← tx_sp y, axis, tx_shift, sweep_tx, h.roll_eq, h.move, sweep_tx]

lemma map_shift (y : V 4) :
    Shooting.map g (a.shift τ) (y + axis τ) = Shooting.map g a y + axis τ := by
  rw [← sweep_fst, h.sweep_shift]; rfl

lemma amp_shift (y : V 4) :
    echoAmp g (a.shift τ) (y + axis τ) = echoAmp g a y := by
  simp only [echoAmp, h.sweep_shift, Coeff.receive_eq, Sky.shift]
  rw [show tx τ 0 = axis τ from rfl, h.apply]

lemma jac_shift (y : V 4) :
    fderiv ℝ (Shooting.map g (a.shift τ)) (y + axis τ) =
    fderiv ℝ (Shooting.map g a) y := by
  rw [← fderiv_comp_add_right, funext (h.map_shift a), fderiv_add_const]

lemma stat_shift (b : Node) (t : ℝ) :
    stat g (a.shift τ) (b.shift τ) (t + τ) = stat g a b t := by
  rw [stat, show axis (t + τ) = axis t + axis τ from (tx_shift ..).symm, h.map_shift, h.apply,
    h.sweep_shift, h.sweep_shift, h.jac_shift, h.jac_shift, time_shift, add_sub_add_right_eq_sub]
  rfl

end Period

/-! ## Rim geometry -/

private lemma ring_mem {r : ℝ} (h : 0.12 ≤ r) (h' : r ≤ 0.139) : r ∈ ringSet :=
  ⟨enter_range.2.le.trans ((by norm_num : (0.113:ℝ) ≤ 0.12).trans h), h'⟩

private lemma rim : radius ∈ ringSet := ring_mem (by norm_num [radius]) le_rfl
private lemma r12 : (0.12:ℝ) ∈ ringSet := ring_mem le_rfl (by norm_num)
private lemma r13 : (0.13:ℝ) ∈ ringSet := ring_mem (by norm_num) (by norm_num)
private lemma r134 : (0.134:ℝ) ∈ ringSet := ring_mem (by norm_num) (by norm_num)
private lemma r135 : (0.135:ℝ) ∈ ringSet := ring_mem (by norm_num) (by norm_num)

variable {g : Fabric} {d : Bool} {p : ℕ} {a b : Node} {l : V 3} {t : ℝ}
local notation "G" => gout d g

lemma ringAt_cross {u : Sky} (h : Profile g d u) {r} (hr : r ∈ ringSet) :
    ringAt G u r = cross g d d u r := by
  let S := {x | rad (sp (u.atTime G (u.t + x)).1) = r}
  have hc := h.crosses d hr
  have hi : IsGreatest S (cross g d d u r - u.t) := by
    constructor
    · simp only [S, mem_ofPred_eq, add_sub_cancel, ← h.home hc.ge]; exact hc.rad_eq
    · intro s hs
      by_contra! he
      have hs' : cross g d d u r < u.t + s := by linarith
      have ge := hc.ge.trans hs'.le
      simp only [S, mem_ofPred_eq, ← h.home ge] at hs
      exact hs'.ne (((h.point d ge).rad_eq_iff hr).mp hs)
  have hi' := Classical.epsilon_spec (show ∃ x, IsGreatest S x from ⟨_, hi⟩)
  unfold ringAt
  rw [hi'.unique hi, add_sub_cancel]

/-- Conditions at a launch label. -/
structure Pad (d : Bool) (g : Fabric) (a : Node) (l : V 3) : Prop where
  live : Shooting.Live (gout d g) a (desk l)
  profile : Profile g d (roll (gout d g) a l)

namespace Pad

variable (h : Pad d g a l)
include h

lemma pass_eq {r} (hr : r ∈ ringSet) :
    passAt G a l r = cross g d d (roll G a l) r :=
  ringAt_cross h.profile hr

lemma anti : StrictAntiOn (passAt G a l) ringSet := by
  intro x hx y hy hlt
  rw [h.pass_eq hx, h.pass_eq hy]
  exact h.profile.anti d hx hy hlt

lemma before {r} (hr : r ∈ ringSet) :
    passAt G a l r < stamp G a l := by
  rw [h.pass_eq hr]; exact h.profile.before hr

lemma rim_le {r} (hr : r ∈ ringSet) : passAt G a l radius ≤ passAt G a l r :=
  h.anti.antitoneOn hr rim hr.2

lemma after (ht : passAt G a l radius ≤ t) : cross g d d (roll G a l) radius ≤ t :=
  h.pass_eq rim ▸ ht

lemma home (ht : passAt G a l radius ≤ t) :
    sweep G a (tx t l) = Flight.sky g d d (roll G a l) t := by
  rw [sweep_tx, h.profile.home (h.after ht)]

lemma rim_rad (ht : passAt G a l radius ≤ t) {r} (hr : r ∈ ringSet) :
    rad (sp (Shooting.map G a (tx t l))) ≤ r ↔ passAt G a l r ≤ t := by
  rw [← sweep_fst, h.home ht, h.pass_eq hr]
  exact (h.profile.point d (h.after ht)).rad_le_iff hr

lemma outgoing (ht : stamp G a l ≤ t) :
    rad (sp (Shooting.map G a (tx t l))) < 0.11 := by
  rw [← sweep_fst, h.home ((h.before rim).le.trans ht)]
  exact h.profile.outgoing ht

lemma through (ht : passAt G a l radius ≤ t) :
    Through G zoneSet (stamp G a l) (roll G a l).phase t :=
  h.profile.through (h.after ht)

lemma clear (ht : passAt G a l radius ≤ t) : ClearRay G a (tx t l) := by
  simpa [ClearRay, shoot] using! And.intro h.live (h.through ht).lives

lemma focus (ht : passAt G a l radius ≤ t) (hne : t ≠ stamp G a l) : Focus G a (tx t l) := by
  refine ⟨h.clear ht, ?_⟩
  simpa [shoot] using! h.profile.lens (h.after ht) hne

lemma clear_start : ClearRay G a (Enlarge.start G a l) := h.clear (h.before rim).le

end Pad

lemma ClearRay.reg {g : Met} {y : V 4} (h : ClearRay g a y) :
    Regular g (Shooting.map g a y) :=
  h.2.finish.1

lemma ClearRay.ne {g : Met} {y : V 4} (h : ClearRay g a y) :
    (sweep g a y).2 ≠ 0 :=
  h.2.finish.2

lemma roll_zero (g d a) : roll (gout d g) a 0 = launch g d a := by simp [roll, launch]

/-- A safe station. -/
structure Station (p : ℕ) (d : Bool) (g : Fabric) (a : Node) : Prop where
  laws : Laws g p
  safe : SafeNode g d a
  live : ∀ᶠ l in 𝓝 0, Shooting.Live (gout d g) a l

lemma station [Shooting.LongAPI] (H : Laws g p) (h : SafeNode g d a) : Station p d g a := by
  refine ⟨H, h, Shooting.LongAPI.live_near ?_ h.valid⟩
  have hp := H.profile h.safe.toOK
  have hr := (hp.through (hp.before rim).le).lives.start.1
  simpa [Sky.t, Sky.phase] using hr

def exitTime (g : Met) (a : Node) (v : V 3) : ℝ := ringAt g (a.event, v) 0.135

lemma edge_eq (g : Met) (a : Node) : edge g a = exitTime g a (momentum g a) := by
  simp [edge, exitTime, passAt, roll, spot_zero]

namespace Station

variable (h : Station p d g a)
include h

lemma ok : OK g d (launch g d a) := h.safe.safe.toOK

lemma prof : Profile g d (launch g d a) := h.laws.profile h.ok

lemma pad : Pad d g a 0 :=
  ⟨by simpa using h.live.self_of_nhds, by rw [roll_zero]; exact h.prof⟩

lemma ne : momentum G a ≠ 0 := h.ok.ne

lemma lt_low : edge G a < low G a := h.pad.anti r134 r135 (by norm_num)

lemma lt_high : low G a < high G a := h.pad.anti r13 r134 (by norm_num)

lemma lt_stop : high G a < a.time := (h.pad.before r13).trans_eq (stamp_zero ..)

lemma lt : edge G a < a.time := h.lt_low.trans (h.lt_high.trans h.lt_stop)

lemma from_rim : passAt G a 0 radius ≤ edge G a := h.pad.rim_le r135

lemma clear (ht : edge G a ≤ t) : ClearRay G a (axis t) :=
  h.pad.clear (h.from_rim.trans ht)

lemma focus (ht : edge G a ≤ t) (hne : t ≠ a.time) : Focus G a (axis t) :=
  h.pad.focus (h.from_rim.trans ht) (by rwa [stamp_zero])

lemma small : rad (sp a.event) < 0.11 := by
  rw [← map_vertex G a]
  exact h.pad.outgoing (by rw [stamp_zero])

lemma regular : Regular G a.event := by
  rw [← map_vertex G a]; exact (h.clear h.lt.le).reg

lemma sweep_eq (ht : edge G a ≤ t) :
    sweep G a (axis t) = Flight.sky g d d (launch g d a) t := by
  rw [axis, h.pad.home (h.from_rim.trans ht), roll_zero]

lemma map_eq (ht : edge G a ≤ t) :
    Shooting.map G a (axis t) = Layout.here g d a t := by
  rw [← sweep_fst, h.sweep_eq ht]; rfl

lemma from_cross : cross g d d (launch g d a) radius ≤ edge G a := by
  rw [← roll_zero]; exact h.pad.after h.from_rim

lemma deriv_here (ht : edge G a ≤ t) :
    deriv (Layout.here g d a) t = pace G (sweep G a (axis t)) := by
  rw [h.sweep_eq ht]; exact (h.prof.point d (h.from_cross.trans ht)).event_deriv

lemma vertical : TimeLike (G a.event) (axis 1) :=
  And.symm (h.laws.vertical h.safe.track)

lemma normal : TimeLike (G a.event) (sliceNormal (G a.event)) :=
  And.symm h.regular.sliced.sliceNormal_time

variable {v : V 3}

lemma pivot (hne : v ≠ 0) : OK g d (a.event, v) := ⟨h.safe.track, hne⟩

private lemma turn (hne : v ≠ 0) : Profile g d (a.event, v) := h.laws.profile (h.pivot hne)

lemma exit_eq (hne : v ≠ 0) : exitTime G a v = cross g d d (a.event, v) 0.135 :=
  ringAt_cross (h.turn hne) r135

lemma entered (hne : v ≠ 0) : cross g d d (a.event, v) radius ≤ exitTime G a v := by
  rw [h.exit_eq hne]; exact ((h.turn hne).crosses d r135).ge

lemma rear_lens (hne : v ≠ 0) (ht : t ∈ Ico (exitTime G a v) a.time) :
    Geometry.Lens G a.time (sp a.event, v) t :=
  (h.turn hne).lens ((h.entered hne).trans ht.1) ht.2.ne

lemma route (hne : v ≠ 0) (ht : exitTime G a v ≤ t) :
    go G a.event v t = Flight.sky g d d (a.event, v) t :=
  ((h.turn hne).home ((h.entered hne).trans ht)).symm

lemma floor : ∃ L : ℝ, ∀ v, v ≠ 0 → L ≤ exitTime G a v := by
  have hc : ContinuousOn (fun v ↦ cross g d d (a.event, v) 0.135) (Metric.sphere 0 1) := by
    intro v hv
    have hn : v ≠ 0 := by rintro rfl; simp at hv
    exact (((h.turn hn).crosses d r135).cd.continuousAt.comp
      (f := fun v ↦ ((a.event, v), 0.135))
      ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨L, hL⟩ := (isCompact_sphere _ _).bddBelow_image hc
  refine ⟨L, fun v hn ↦ ?_⟩
  let r := ‖v‖⁻¹
  have hr : 0 < r := by unfold r; positivity
  have he (t : ℝ) :
      (Sky.atTime G (a.event, r • v) t).1 = (Sky.atTime G (a.event, v) t).1 := by
    change tx t (ray G a.time (rescale r (sp a.event, v)) t).1 = _
    rw [ray_rescale hr]; rfl
  have hx : exitTime G a (r • v) = exitTime G a v := by
    simp_rw [exitTime, ringAt, he]; rfl
  rw [← hx, h.exit_eq (smul_ne_zero hr.ne' hn)]
  apply hL
  refine ⟨_, ?_, rfl⟩
  simp [norm_smul, r, hn]

end Station

/-! ## Sweeps -/

def space (b : Node) (L : ℝ) : Set (V 4) := cylinder 0.138 L (b.time + 0.5)

def outer : Set (V 4) := {z | 0.12 < rad (sp z)}

def Above (g : Met) (b : Node) (L : ℝ) : Prop := ∀ v, v ≠ 0 → L < exitTime g b v

def short (g : Met) (a b : Node) : Trace where
  lo := a.time
  hi := b.time + 1
  sky t := sweep g a (axis t)

def far (d : Bool) (g : Fabric) (b : Node) (L : ℝ) : Trace where
  lo := L
  hi := b.time + 1
  sky := finalDir g d

namespace Station

variable (hb : Station p d g b) {L : ℝ}
include hb

lemma above (t : ℝ) : ∃ L, Above G b L ∧ L < t :=
  let ⟨k, hk⟩ := hb.floor
  let ⟨_, hl⟩ := exists_lt (min k t)
  ⟨_, fun v hn ↦ (lt_min_iff.mp hl).1.trans_le (hk v hn), (lt_min_iff.mp hl).2⟩

lemma above_edge (hL : Above G b L) : L < edge G b := by
  rw [edge_eq]; exact hL _ hb.ne

lemma exits (hL : Above G b L) (v) (hn : v ≠ 0) :
    Shard.Exits G (space b L) outer b.event v (exitTime G b v) := by
  have hp := hb.turn hn
  have hlt : exitTime G b v < b.time := by
    rw [hb.exit_eq hn]; exact hp.before r135
  refine ⟨hlt, ⟨(hp.through (hb.entered hn)).lives, ?_⟩, ?_⟩
  · intro t ht
    change t ∈ uIcc b.time _ at ht
    rw [uIcc_of_ge hlt.le] at ht
    refine ⟨?_, (hL v hn).trans_le ht.1, ht.2.trans_lt (lt_add_of_pos_right _ (by norm_num))⟩
    change rad (sp (go _ b.event _ _).1) < _
    rw [hb.route hn ht.1]
    have ha := hp.point d ((hb.entered hn).trans ht.1)
    exact ((ha.rad_le_iff r135).mpr ((hb.exit_eq hn).symm.trans_le ht.1)).trans_lt (by norm_num)
  · change 0.12 < rad (sp (go _ b.event _ _).1)
    rw [hb.route hn le_rfl, hb.exit_eq hn, (hp.crosses d r135).rad_eq]
    norm_num

lemma sweep_far (hL : Above G b L) :
    Sweep G (space b L) outer b (exitTime G b) (far d g b L) := by
  refine ⟨hb.live, hb.exits hL, fun _ hn _ ↦ hb.rear_lens hn, ?_⟩
  intro v hn t ht _
  rw [hb.route hn ht.1]
  have H := hb.laws.final d
  intro _ he
  refine ⟨⟨(hL v hn).trans_le ht.1, ht.2.trans_lt (lt_add_one _)⟩, ?_,
    H.transverse (hb.pivot hn) ((hb.entered hn).trans ht.1) he.symm⟩
  change (finalDir g d t).2 ≠ 0
  exact fun hx ↦ by simpa [hx] using H.unit t

lemma misses_far (ht : edge G b ≤ t) :
    (finalDir g d t).1 ≠ (sweep G b (axis t)).1 := by
  rw [hb.sweep_eq ht]
  exact (hb.safe.safe.avoids _ (hb.from_cross.trans ht)).symm

variable (ha : Station p d g a)
include ha

lemma sweep_short (he : Earlier g d a.event b.event) (hL : Above G b L) :
    Sweep G (space b L) outer b (exitTime G b) (short G a b) := by
  refine ⟨hb.live, hb.exits hL, fun _ hn _ ↦ hb.rear_lens hn, ?_⟩
  intro v hn t ht ht'
  have hl := ha.lt.le.trans ht'.1
  have hu := ha.from_cross.trans hl
  dsimp only [short]
  rw [hb.route hn ht.1, ha.sweep_eq hl]
  intro hm
  have hc := ha.laws.contact ha.ok (hb.pivot hn) (by simpa using he)
    ⟨hu, (hb.entered hn).trans ht.1, hm⟩
  exact ⟨⟨by simpa using hc.between.1, ht.2.trans_lt (lt_add_one _)⟩,
    (ha.prof.point d hu).ne, hc.transverse.symm⟩

lemma misses_short (ht : a.time ≤ t) (ht' : edge G b ≤ t)
    (hn : ¬ Hit g d (launch g d a) (launch g d b) t) :
    (sweep G a (axis t)).1 ≠ (sweep G b (axis t)).1 := by
  have hl := ha.lt.le.trans ht
  rw [ha.sweep_eq hl, hb.sweep_eq ht']
  exact fun he ↦ hn ⟨ha.from_cross.trans hl, hb.from_cross.trans ht', he⟩

end Station

/-! ## Stats at contact -/

structure Strike (p : ℕ) (d : Bool) (g : Fabric) (a b : Node) (t : ℝ) : Prop where
  left : Station p d g a
  right : Station p d g b
  earlier : Earlier g d a.event b.event
  hit : Hit g d (launch g d a) (launch g d b) t

namespace Strike

variable (h : Strike p d g a b t)
include h

lemma contact : Contact g d (launch g d a) (launch g d b) t :=
  h.left.laws.contact h.left.ok h.right.ok (by simpa using h.earlier) h.hit

lemma left_lt : a.time < t := by simpa using h.contact.between.1

lemma right_gt : t < b.time := by simpa using h.contact.between.2

lemma edge_lt : edge G a < t := h.left.lt.trans h.left_lt

lemma interior : t ∈ Ioo (high G b) b.time := by
  refine ⟨?_, h.right_gt⟩
  rw [high, h.right.pad.pass_eq r13, roll_zero]
  apply ((h.right.prof.point d h.hit.right).rad_lt_iff r13).mp
  rw [← h.hit.eq]
  exact (h.left.prof.outgoing h.contact.between.1.le).trans (by norm_num)

lemma exit_lt : edge G b < t := h.right.lt_low.trans (h.right.lt_high.trans h.interior.1)

lemma meets : Shooting.map G a (axis t) = Shooting.map G b (axis t) := by
  rw [h.left.map_eq h.edge_lt.le, h.right.map_eq h.exit_lt.le]; exact h.hit.eq

lemma focus_a : Focus G a (axis t) := h.left.focus h.edge_lt.le h.left_lt.ne'

lemma focus_b : Focus G b (axis t) := h.right.focus h.exit_lt.le h.right_gt.ne

lemma pace_eq : pace G (sweep G a (axis t)) = (stat G a b t).v := by
  unfold pace
  rw [sweep_fst, h.meets]; rfl

lemma charge_eq :
    charge G a (axis t) =
      Coeff.sendOut (stat G a b t).G (stat G a b t).q (stat G a b t).offset := by
  rw [charge, Coeff.send_eq, sweep_fst, h.meets]
  simp only [axis, sp_tx, stamp_zero]
  rfl

variable [Shooting.API]

lemma good : (stat G a b t).Good := by
  have hl := h.focus_a.lit
  rw [h.meets] at hl
  refine ⟨h.focus_b.lit, hl, ?_⟩
  change pace G (sweep G b (axis t)) ≠ _
  rw [← h.pace_eq, h.left.sweep_eq h.edge_lt.le, h.right.sweep_eq h.exit_lt.le]
  exact h.contact.transverse.symm

lemma frame : Layout.Frame g d a b t (stat G a b t).screen := by
  rw [Layout.Frame, h.left.deriv_here h.edge_lt.le, h.right.deriv_here h.exit_lt.le, h.pace_eq]
  exact h.good.frame

end Strike

/-! ## Aperture conditions -/

section

/-- A label suitable for reading (incoming to station). -/
structure Incoming (g : Met) (a : Node) (l : V 3) : Prop where
  ramp : low g a < high g a
  before : high g a < stamp g a l
  late : stamp g a l < a.time + 1
  cd : ContDiffAt ℝ ∞ (stamp g a) l
  cd_map (t : ℝ) : low g a ≤ t → ContDiffAt ℝ ∞ (Shooting.map g a) (tx t l)
  cd_amp (t : ℝ) : low g a ≤ t → ContDiffAt ℝ ∞ (echoAmp g a) (tx t l)
  small (t : ℝ) : low g a ≤ t → rad (sp (Shooting.map g a (tx t l))) ≤ 0.135
  det (t : ℝ) : t ∈ Ico (low g a) (stamp g a l) →
    (jacmat (Shooting.map g a) (tx t l)).det ≠ 0
  collar (kick : ℝ) :
    (∀ t ∈ Ico kick (stamp g a l), rad (sp (Shooting.map g a (tx t l))) < 0.138) →
      ∀ t ∈ Icc kick (high g a), 0.12 < rad (sp (Shooting.map g a (tx t l)))

/-- A label suitable for sending. -/
structure Outgoing (g : Met) (a : Node) (l : V 3) : Prop where
  early : a.time - 1 < stamp g a l
  late : stamp g a l < a.time + 1
  cd : ContDiffAt ℝ ∞ (stamp g a) l
  cd_map (t : ℝ) : stamp g a l ≤ t → ContDiffAt ℝ ∞ (Shooting.map g a) (tx t l)
  cd_src (t : ℝ) : stamp g a l ≤ t → ContDiffAt ℝ ∞ (charge g a) (tx t l)
  small (t : ℝ) : stamp g a l ≤ t → rad (sp (Shooting.map g a (tx t l))) < 0.11

variable {m : Met}

lemma norm_desk (x : Desk) : ‖desk.symm x‖ = ‖x‖ := by
  simp [desk_symm, norm_tx, Prod.norm_def]

lemma desk_mem {r : ℝ} {x : Desk} (h : x ∈ Metric.ball 0 r) :
    desk.symm x ∈ Metric.ball 0 r := by
  simpa [Metric.mem_ball, norm_desk] using h

lemma physical {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)
    {r : ℝ} (hr : 0 < r) (h : ∀ l ∈ Metric.ball 0 r, Incoming m a l) :
    (listen m a χ).Physical m a χ r := by
  refine ⟨⟨(h 0 (Metric.mem_ball_self hr)).ramp, fun l hl ↦ (h l hl).before,
    fun l hl ↦ (h l hl).cd, ?_, ?_, ?_⟩, hc.continuous, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro y hy ht
    simpa using! (h _ hy).cd_map (y 0) ht.1
  · intro y hy ht
    have ht' : ContDiffAt ℝ ∞ (echoAmp m a) y := by
      simpa using (h _ hy).cd_amp (y 0) ht.1
    exact (hc.comp (contDiff_apply ℝ ℝ 0)).contDiffAt.smul ht'
  · intro y hy ht
    simpa using! (h _ hy).det (y 0) ht
  · intro l t; rw [← sweep_sky]; rfl
  · intro l t; rw [← sweep_sky]; rfl
  · intro l kick hl _
    have hi := h _ (desk_mem hl)
    simp_rw [← sweep_sky, sweep_fst]
    exact fun hk hstay ↦
      ⟨lt_of_not_ge fun hle ↦ not_lt_of_ge (hi.small kick hle)
        ((by norm_num : (0.135:ℝ) < 0.136).trans hk.1), hi.collar _ hstay⟩

private lemma translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : V 4) {f : V 4 → E} {y : V 4}
    (h : ContDiffAt ℝ ∞ (fun z ↦ f (z+x)) y) : ContDiffAt ℝ ∞ f (y+x) := by
  rw [← add_sub_cancel_right y x] at h
  simpa using h.fun_comp (y+x) (contDiffAt_id.sub contDiffAt_const)

lemma Incoming.shift [Node.Theory] (h : Incoming m a l) {τ} (hp : Period m τ) :
    Incoming m (a.shift τ) l := by
  have hr (t : ℝ) : sp (Shooting.map m (a.shift τ) (tx (t+τ) l)) =
      sp (Shooting.map m a (tx t l)) := by
    rw [← tx_shift, show tx τ 0 = axis τ from rfl, hp.map_shift, sp_add]
    simp [axis]
  have all (P : ℝ → Prop) : (∀ t, P t) ↔ ∀ t, P (t+τ) :=
    ⟨fun H _ ↦ H _, fun H t ↦ by simpa using H (t-τ)⟩
  constructor
  · simpa [hp.low_shift, hp.high_shift] using h.ramp
  · simpa [hp.high_shift, hp.stamp_shift] using h.before
  · rw [hp.stamp_shift, time_shift, add_right_comm a.time]; exact add_lt_add_left h.late _
  · rw [funext (hp.stamp_shift a)]
    exact h.cd.add contDiffAt_const
  · rw [all]; intro t
    rw [hp.low_shift, add_le_add_iff_right, ← tx_shift]
    intro ht
    apply translate (axis τ)
    rw [funext (hp.map_shift a)]
    exact (h.cd_map t ht).add contDiffAt_const
  · rw [all]; intro t
    rw [hp.low_shift, add_le_add_iff_right, ← tx_shift]
    intro ht
    apply translate (axis τ)
    rw [funext (hp.amp_shift a)]
    exact h.cd_amp t ht
  · rw [all]; simpa [hp.low_shift, hr] using h.small
  · rw [all]; intro t
    rw [← tx_shift, show tx τ 0 = axis τ from rfl]
    simpa [hp.low_shift, hp.stamp_shift, mem_Ico, jacmat, pd, hp.jac_shift] using h.det t
  · rw [all]; intro k
    conv => lhs; rw [all]
    conv => rhs; rw [all]
    simpa [hp.high_shift, hp.stamp_shift, hr, mem_Ico, mem_Icc] using h.collar k

end

def split (u : Sky × ℝ) : ℝ × Phase × ℝ := (u.1.t, u.1.phase, u.2)
def joinSky (u : ℝ × Phase) : Sky := Sky.ofPhase u.1 u.2

lemma cd_split {k} : ContDiff ℝ k split :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_fst.fst).prodMk
    ((contDiff_fst.fst.sp.prodMk contDiff_fst.snd).prodMk contDiff_snd)

lemma cd_joinSky {k} : ContDiff ℝ k joinSky :=
  (contDiff_fst.tx contDiff_snd.fst).prodMk contDiff_snd.snd

lemma cd_ray {g : Met} (hg : ContDiff ℝ ∞ g) (s : ℝ × Phase × ℝ)
    (hl : Lives g s.1 s.2.1 s.2.2) :
    ContDiffAt ℝ ∞ (inputs (ray g)) s :=
  hl.cd (by simp) (by simp) (fun _ _ ↦ hg.contDiffAt)

lemma ClearRay.cd {g : Met} {y : V 4} (h : ClearRay g a y)
    (hg : ContDiff ℝ ∞ g) (hr : ContDiffAt ℝ ∞ (roll g a) (sp y)) :
    ContDiffAt ℝ ∞ (sweep g a) y := by
  have ht := (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt (x := y) (n := ∞)
  have hs : ContDiffAt ℝ ∞ (shoot g a) y :=
    cd_split.comp_contDiffAt y ((hr.fun_comp y contDiffAt_id.sp).prodMk ht)
  exact cd_joinSky.comp_contDiffAt y (ht.prodMk ((cd_ray hg _ h.2).comp y hs))

lemma Pad.air [Shooting.API] (h : Pad d g a l) (hb : low G a < high G a)
    (hlo : passAt G a l 0.135 < low G a) (hhi : high G a < passAt G a l 0.12)
    (hw : stamp G a l ∈ Ioo (a.time - 1) (a.time + 1))
    (hg : ContDiff ℝ ∞ G) (hr : ContDiffAt ℝ ∞ (roll G a) l) :
    Incoming G a l ∧ Outgoing G a l := by
  have before := hhi.trans (h.before r12)
  have hl := (hb.trans before).le
  have he := (h.rim_le r135).trans hlo.le
  have hs : ContDiffAt ℝ ∞ (stamp G a) l := (contDiff_apply ℝ ℝ 0).comp_contDiffAt _ hr.fst
  have hc (t) (ht : low G a ≤ t) := h.clear (he.trans ht)
  have hd (t) (ht : low G a ≤ t) := (hc t ht).cd hg (by simpa using hr)
  have hd' (t) (ht : low G a ≤ t) := (hg.comp_contDiffAt _ (hd t ht).fst).prodMk (hd t ht).snd
  refine ⟨⟨hb, before, hw.2, hs, fun t ht ↦ (hd t ht).fst, ?_, ?_, ?_, ?_⟩,
    ⟨hw.1, hw.2, hs, fun t ht ↦ (hd t (hl.trans ht)).fst, ?_, fun _ ↦ h.outgoing⟩⟩
  · intro t ht
    exact pipe (hd' t ht) ((Coeff.cd_read (hc t ht).reg.sliced (hc t ht).ne).of_le le_top)
  · exact fun t ht ↦ (h.rim_rad (he.trans ht) r135).mpr (hlo.le.trans ht)
  · exact fun t ht ↦ (h.focus (he.trans ht.1) ht.2.ne).det
  · intro kick hk t ht
    have he' : passAt G a l radius ≤ kick := by
      by_contra! he'
      have hlt := hk _ ⟨he'.le, h.before rim⟩
      rw [← sweep_fst, h.home le_rfl, h.pass_eq rim, (h.profile.crosses d rim).rad_eq] at hlt
      norm_num [radius] at hlt
    exact lt_of_not_ge fun hf ↦ not_lt_of_ge ((h.rim_rad (he'.trans ht.1) r12).mp hf)
      (ht.2.trans_lt hhi)
  · intro t ht
    have hct := hc t (hl.trans ht)
    have hs' : ContDiffAt ℝ ∞ (fun y ↦ stamp G a (sp y)) (tx t l) := by
      apply ContDiffAt.fun_comp _ (f := sp) _ contDiffAt_id.sp
      simpa using hs
    exact pipe ((hd' t (hl.trans ht)).prodMk (hs'.sub (contDiff_apply ℝ ℝ 0).contDiffAt))
      ((Coeff.cd_send hct.reg.sliced hct.ne _).of_le le_top)

/-! ## Runway estimates in families -/

def region : Set (V 4) := {x | rad (sp x) < 0.14}

lemma region_open : IsOpen region :=
  isOpen_lt (continuous_rad.comp continuous_id.sp) continuous_const

lemma zone_sub : zoneSet ⊆ region :=
  fun _ hx ↦ lt_of_le_of_lt (show rad _ ≤ radius from hx) (by norm_num [radius])

/-- Reference geometry and nearby geometries at order `m`, all viewed on one side. -/
structure Deck where
  n : ℕ
  p : ℕ
  d : Bool
  g : Fabric
  g' : Hy Fabric
  m : ℕ
  high : 5 ≤ m
  course : Course n p g
  cd : IsCd m g
  drift : Drift m p g' g
  laws : Laws g p
  laws' : Ev (Laws g' p)
  reg : ∀ x ∈ region, Regular (gout d g) x
  reg' : Ev (∀ x ∈ region, Regular (gout d g') x)
  steady : Steady n p m g' g

namespace Deck

lemma regular_of_course [ReverseAPI] {n : ℕ} (h : Course n p g) (d : Bool) :
    ∀ x ∈ region, Regular (gout d g) x := by
  have hc := gout_cd (by decide) h.cd d
  intro x hx
  refine ⟨(hc.of_le (by decide)).contDiffAt, ?_⟩
  filter_upwards [region_open.mem_nhds hx] with y hy
  exact ReverseAPI.sliced (h.base d) (le_of_lt hy)
def build [Flight.API] [ReverseAPI] {n m : ℕ} {g' : Hy Fabric}
    (d : Bool) (hm : 5 ≤ m) (hc : Course n p g) (hd : IsCd m g) (hf : Drift m p g' g) : Deck :=
  let hs := hf.steady hm hc hd
  ⟨n, p, d, g, g', m, hm, hc, hd, hf, hc.laws, hs.course.mono (fun hi ↦ hi.laws),
    regular_of_course hc d, hs.course.mono (fun hi ↦ regular_of_course hi d), hs⟩

variable (D : Deck)

abbrev old := gout D.d D.g
abbrev now : Hy Met := gout D.d D.g'
abbrev k := D.m - 1

def Smooth : Prop := Ev (IsCd ∞ D.g')

lemma high_k : 4 ≤ D.k := by have := D.high; unfold k; omega

lemma k_le : D.k ≤ D.m := Nat.sub_le ..

lemma period {τ : Hy ℝ} (h : Ev (∃ n : ℤ, τ = Cyl.shift (n * D.p))) :
    Ev (Period D.now τ) := by
  filter_upwards [h, D.drift.echo] with _ ⟨n, he⟩ hd
  rw [he]
  exact gout_period hd _ _

lemma tends (x) : TendsCAt D.m uf (fun _ ↦ D.now) D.old x :=
  D.drift.goutC' D.cd D.d x

lemma cloud {x} (hx : x ∈ region) : Cloud x (Regular D.now) :=
  fun _ hy ↦ (D.reg'.and (hy.mem (region_open.mem_nhds hx))).mono
    (fun ⟨hi, hy⟩ ↦ hi _ hy)

private lemma ray_tends {s t e} (h : Through D.old region s e t) :
    TendsCAt D.k uf (fun _ ↦ inputs (ray D.now)) (inputs (ray D.old)) (s, e, t) ∧
    Cloud (s, e, t) (fun x ↦ Lives D.now x.1 x.2.1 x.2.2) := by
  have hm : (D.k : ℕ∞ω)+1 ≤ D.m := by
    exact_mod_cast (show D.k+1 ≤ D.m by unfold k; have := D.high; omega)
  have hk : 1 ≤ (D.k : ℕ∞ω) := by exact_mod_cast le_trans (by decide) D.high_k
  rw [cloud_iff]
  exact h.lives.tends hk (by simp) (fun _ _ ↦ (D.tends _).of_le hm)
    (fun u hu ↦ cloud_iff.mp (D.cloud (h.mem u hu)))

namespace Smooth

variable {D} (h : D.Smooth)
include h

lemma cd : Ev (ContDiff ℝ ∞ D.now) :=
  Ev.mono h (fun hi ↦ gout_cd le_rfl hi _)

lemma strong (x) : Strong D.m D.now D.old x :=
  ⟨Eventually.of_forall D.tends, fun _ _ ↦ h.cd.mono (fun hi ↦ hi.contDiffAt)⟩

lemma strong_ray {s t e} (hl : Through D.old zoneSet s e t) :
    Strong D.k (inputs (ray D.now)) (inputs (ray D.old)) (s, e, t) := by
  have hr := hl.mono zone_sub
  refine ⟨(hr.eventually region_open).mono (fun _ hx ↦ (D.ray_tends hx).1), ?_⟩
  intro y hy
  filter_upwards [h.cd, (D.ray_tends hr).2 hy] with _ hc hy' using cd_ray hc _ hy'

end Smooth

/-- A station, with one nearby. -/
structure Site (a : Node) (a' : Hy Node) : Prop where
  base : Station D.p D.d D.g a
  near : Near (𝓝 a) a'
  tends : ∀ᶠ l in 𝓝 0, TendsCAt D.m uf (fun _ ↦ roll D.now a') (roll D.old a) l
  live : Cloud 0 (fun l ↦ Shooting.Live D.now a' (desk l))
  cd : D.Smooth → Cloud 0 (fun l ↦ ContDiffAt ℝ ∞ (roll D.now a') l)

variable {a' b' : Hy Node}

lemma site [Shooting.API] [Shooting.LongAPI]
    (ha : SafeNode D.g D.d a) (hn : Near (𝓝 a) a') :
    D.Site a a' := by
  have hb := station D.laws ha
  have hk : 2 ≤ D.m := le_trans (by decide) D.high
  have hr := hb.regular
  have hc := D.cloud (x := a.event) (hb.small.trans (by norm_num))
  have ht := Shooting.LongAPI.spot_near ha.valid hn hk
    (Eventually.of_forall D.tends) hr.sliced_near
  have h := Shooting.API.spot ha.valid hn hk (D.tends _) hr.sliced
    (fun _ hx ↦ (hc hx).mono (fun hi ↦ hi.sliced))
  have hd : Tendsto desk (𝓝 0) (𝓝 0) := by simpa using desk.continuous.tendsto 0
  refine ⟨hb, hn, (hd.eventually ht).mono ?_, ?_, ?_⟩
  · exact fun _ ht' ↦ desk.contDiff.contDiffAt.tendsCAt.andThen ht'
  · exact fun _ hl ↦ h.2.1 _ (hd.comp hl)
  · intro hs l hl
    exact (h.2.2 (hs.strong _).cd _ (hd.comp hl)).mono
      (fun hi ↦ hi.comp (f := desk) l desk.contDiff.contDiffAt)

end Deck

lemma near_tx {n : ℕ} {x : V n} {t' : Hy ℝ} {x' : Hy (V n)}
    (ht : Near (𝓝 t) t') (hx : Near (𝓝 x) x') :
    Near (𝓝 (tx t x)) (tx t' x') :=
  (ht.prodMk hx).map_nhds (txCLE n).continuous.continuousAt

lemma near_axis {t' : Hy ℝ} (ht : Near (𝓝 t) t') : Near (𝓝 (axis t)) (axis t') :=
  near_tx ht (Near.const _)

lemma near_sp {n} {x : V (n+1)} {x' : Hy (V (n+1))} (hx : Near (𝓝 x) x') :
    Near (𝓝 (sp x)) (sp x') :=
  hx.map_nhds continuousAt_id.sp

lemma near_sp_axis {y : Hy (V 4)} (hy : Near (𝓝 (axis t)) y) : Near (𝓝 0) (sp y) := by
  simpa [axis] using near_sp hy

variable {D : Deck} {a' b' : Hy Node}

namespace Deck.Site

variable (h : D.Site a a') {l' : Hy (V 3)}
include h

lemma time : Near (𝓝 a.time) a'.time := h.near.fst.apply 0

lemma roll_near (hl : Near (𝓝 0) l') :
    Near (𝓝 (launch D.g D.d a)) (roll D.now a' l') := by
  rw [← roll_zero]; exact h.tends.self_of_nhds.near hl

lemma stamp_near (hl : Near (𝓝 0) l') : Near (𝓝 a.time) (stamp D.now a' l') := by
  simpa using! (h.roll_near hl).fst.apply 0

lemma pad : Cloud 0 (Pad D.d D.g' a') := by
  intro l' hl
  filter_upwards [h.live hl, D.laws', D.steady.safe h.base.safe.safe (h.roll_near hl)] with
    _ hi hL hs using ⟨hi, hL.profile hs.toOK⟩

lemma pass_near (hl : Near (𝓝 0) l') {r} (hr : r ∈ ringSet) :
    Near (𝓝 (passAt D.old a 0 r)) (passAt D.now a' l' r) := by
  rw [h.base.pad.pass_eq hr, roll_zero]
  apply ((D.steady.crossC h.base.ok D.d r hr).near ((h.roll_near hl).prodMk (Near.const _))).congr
  filter_upwards [h.pad hl] with _ hp using (hp.pass_eq hr).symm

lemma low_near : Near (𝓝 (low D.old a)) (low D.now a') :=
  h.pass_near (Near.const _) r134

lemma high_near : Near (𝓝 (Signal.high D.old a)) (Signal.high D.now a') :=
  h.pass_near (Near.const _) r13

lemma at_edge (ht : edge D.old a ≤ t) {t' : Hy ℝ} (ht' : Near (𝓝 t) t')
    (hl : Near (𝓝 0) l') : Ev (passAt D.now a' l' radius < t') :=
  (h.pass_near hl rim).ev_lt ht'
    ((h.base.pad.anti r135 rim (by norm_num [radius])).trans_le ht)

lemma map_here (ht : edge D.old a ≤ t) {t' : Hy ℝ} (ht' : Near (𝓝 t) t') :
    Ev (Shooting.map D.now a' (axis t') = Layout.here D.g' D.d a' t') := by
  filter_upwards [h.at_edge ht ht' (Near.const _), h.pad (Near.const _)] with _ he hp
  rw [axis, ← sweep_fst, hp.home he.le, roll_zero]; rfl

lemma focus (ht : edge D.old a ≤ t) (hlt : t < a.time) :
    Cloud (axis t) (Focus D.now a') := by
  intro y hy
  have hl := near_sp_axis hy
  have ht' : Near (𝓝 t) (y 0) := hy.apply 0
  filter_upwards [h.pad hl, h.at_edge ht ht' hl, ht'.ev_lt (h.stamp_near hl) hlt] with
    _ hp he hne
  simpa using hp.focus he.le hne.ne

lemma air [Shooting.API] (hs : D.Smooth) :
    Cloud 0 (fun l ↦ Incoming D.now a' l ∧ Outgoing D.now a' l) := by
  have hr := h.low_near.ev_lt h.high_near h.base.lt_high
  intro l' hl
  have hlo := (h.pass_near hl r135).ev_lt h.low_near h.base.lt_low
  have hhi := h.high_near.ev_lt (h.pass_near hl r12) (h.base.pad.anti r12 r13 (by norm_num))
  have hw := near_Ioo (h.time.sub (Near.const 1)) (h.time.add (Near.const 1))
    (h.stamp_near hl) ⟨sub_one_lt _, lt_add_one _⟩
  filter_upwards [h.pad hl, hr, hlo, hhi, hw, hs.cd, h.cd hs hl] with
    _ hp hr' hl' hh' hw' hg hc using hp.air hr' hl' hh' hw' hg hc

lemma through (ht : edge D.old a ≤ t) :
    Through D.old zoneSet (shoot D.old a (axis t)).1 (shoot D.old a (axis t)).2.1
      (shoot D.old a (axis t)).2.2 := by
  unfold shoot axis
  rw [sp_tx]
  exact h.base.pad.through (h.base.from_rim.trans ht)

/-- Rough geometries too: through the edge, the whole jet varies continuously. -/
lemma sweep_tends (ht : edge D.old a ≤ t) :
    TendsCAt D.k uf (fun _ ↦ sweep D.now a') (sweep D.old a) (axis t) := by
  have ht₀ : TendsCAt D.k uf (fun _ y ↦ y 0) (fun y ↦ y 0) (axis t) :=
    (contDiff_apply ℝ ℝ 0).contDiffAt.tendsCAt
  have hr := h.tends.self_of_nhds.of_le
    (show (D.k : ℕ∞ω) ≤ D.m by exact_mod_cast D.k_le)
  rw [← show sp (axis t) = 0 by simp [axis]] at hr
  have hr' := (contDiffAt_id (x := axis t)).sp.tendsCAt.andThen hr
  have hx := (hr'.prodMk ht₀).andThen cd_split.contDiffAt.tendsCAt
  have hy := hx.andThen (D.ray_tends ((h.through ht).mono zone_sub)).1
  exact (ht₀.prodMk hy).andThen cd_joinSky.contDiffAt.tendsCAt

lemma impact_near [Shooting.API] (hb : D.Site b b') (hc : Strike D.p D.d D.g a b t)
    {t' : Hy ℝ} (ht : Near (𝓝 t) t') :
    Near (𝓝 (stat D.old a b t).spark) (stat D.now a' b' t').spark ∧
    Near (𝓝 (stat D.old a b t).screen) (stat D.now a' b' t').screen ∧
    Near (𝓝 (stat D.old a b t).aim) (stat D.now a' b' t').aim := by
  have ha := h.sweep_tends hc.edge_lt.le
  have hb' := hb.sweep_tends hc.exit_lt.le
  have hk : (0:ℕ∞ω) + 1 ≤ D.k := by
    exact_mod_cast (le_trans (by decide : 0+1 ≤ 4) D.high_k)
  have hy := near_axis ht
  exact hc.good.stable ((D.tends _).near (hb'.fst.near hy)) (hb'.snd.near hy)
    (ha.snd.near hy) ((hb'.fst.fderiv_right hk).near hy) ((ha.fst.fderiv_right hk).near hy)
    (h.time.sub ht)

variable (hs : D.Smooth)
include hs

lemma strong_roll : Strong D.k (roll D.now a') (roll D.old a) 0 :=
  Strong.of_le ⟨h.tends, h.cd hs⟩ D.k_le

lemma strong_stamp : Strong D.k (stamp D.now a') (stamp D.old a) 0 :=
  (h.strong_roll hs).fst.time

lemma strong_center : Strong D.k (a'.center D.now) (a.center D.old) 0 :=
  ((Strong.id.tx (Strong.const (Near.const (0 : V 2)))).to
    (h.strong_roll hs) tx_zero_zero).fst

lemma strong_sweep (ht : edge D.old a ≤ t) :
    Strong D.k (sweep D.now a') (sweep D.old a) (axis t) := by
  have hi := Strong.id (k := D.k) (x := axis t)
  have hr := hi.sp.to (h.strong_roll hs) (by simp [axis])
  have hx := (hr.pair hi.time).post_fixed cd_split
  have hy := hx.post (hs.strong_ray (h.through ht))
  exact (hi.time.pair hy).post_fixed cd_joinSky

lemma strong_map (ht : edge D.old a ≤ t) :
    Strong D.k (Shooting.map D.now a') (Shooting.map D.old a) (axis t) :=
  (h.strong_sweep hs ht).fst

lemma strong_amp (ht : edge D.old a ≤ t) :
    Strong D.k (echoAmp D.now a') (echoAmp D.old a) (axis t) := by
  have hy := h.base.clear ht
  have hr := h.strong_sweep hs ht
  exact ((hr.fst.post ((hs.strong _).of_le D.k_le)).pair hr.snd).post
    (.analytic (Coeff.cd_read hy.reg.sliced hy.ne))

lemma strong_charge (ht : edge D.old a ≤ t) :
    Strong D.k (charge D.now a') (charge D.old a) (axis t) := by
  have hi := Strong.id (k := D.k) (x := axis t)
  have ht' := (hi.sp.to (h.strong_stamp hs) (by simp [axis])).sub hi.time
  have hy := h.base.clear ht
  have hr := h.strong_sweep hs ht
  exact (((hr.fst.post ((hs.strong _).of_le D.k_le)).pair hr.snd).pair ht').post
    (.analytic (Coeff.cd_send hy.reg.sliced hy.ne _))

lemma seed : Enlarge.Seed D.k D.old D.now a a' := by
  refine ⟨h.strong_center hs, h.strong_map hs h.base.lt.le, ?_, ?_⟩
  · have hr : Tendsto (fun l ↦ (roll D.old a l).1) (𝓝 0) (𝓝 a.event) := by
      rw [← launch_event D.g D.d, ← roll_zero]
      exact (h.strong_roll hs).fst.cd₀.continuousAt
    have hd : Tendsto desk (𝓝 0) (𝓝 0) := by simpa using desk.continuous.tendsto 0
    filter_upwards [hr.eventually h.base.regular.eventually, hd.eventually h.base.live] with
      l hr' hl
    simp only [ClearRay, shoot, Enlarge.start, sp_tx]
    refine ⟨hl, lives_refl ⟨?_, hl.ne⟩⟩
    simpa [Sky.t, Sky.phase] using! hr'
  · exact fun _ hl ↦ (h.pad hl).mono fun hp ↦ hp.clear_start

omit hs in
lemma center_slope (r : ℝ) :
    slope (a.center D.old) 0 r 0 = r • sliceNormal (D.old a.event) := by
  simpa [Enlarge.center, Enlarge.frozen] using
    Enlarge.center_frozen h.base.live.self_of_nhds 0 r

lemma stamp_mono {r s : Hy ℝ} (hr : Near (𝓝 0) r) (hs' : Near (𝓝 0) s) :
    Ev (r ≤ s → a'.stamp D.now r ≤ a'.stamp D.now s) := by
  have hj : 0+1 ≤ D.k := le_trans (by decide) D.high_k
  have hd : Near (𝓝 0) (s - r) := by simpa using hs'.sub hr
  have hc := ((h.strong_center hs).secant hj).nears
    (hr.prodMk ((Near.const 1).prodMk hd)) ((h.center_slope 1).trans (one_smul ..))
  filter_upwards [(Near.const 0).ev_lt (hc.apply 0) h.base.normal.1] with _ hi hle
  have he := Enlarge.smul_slope (a'.center D.now) r 1 (s - r)
  rw [smul_eq_mul, mul_one, add_sub_cancel] at he
  rw [Node.stamp, Node.stamp, he]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) hi.le)

end Deck.Site

/-! ## Hearing across a long delay

Reset a late ray at the start of a local window; projectively, we see
the final generator in the limit. We need control of *time-only*
jets here; the joint jets of position and sender amplitude need only
a crude exponential estimate.
-/

lemma finite_lt {r s : Hy ℝ} (hr : Near (𝓝 t) r) (hs : Near atTop s) :
    Ev (r < s) := by
  filter_upwards [hr.mem (gt_mem_nhds (lt_add_one t)),
    hs.mem (mem_atTop (t+1))] with _ h h' using lt_of_lt_of_le h h'

private def reset (d : Bool) (g : Fabric) (a : Node) (l : V 3) (τ : ℝ) : Phase :=
  normed (Flight.sky g d d (roll (gout d g) a l) τ).phase

private lemma reset_ray (h : Pad d g a l) {τ : ℝ} (ht : Period G τ)
    (hτ : stamp G a l ≤ τ) (hs : stamp G a l ≤ t + τ) :
    Shooting.map G a (tx (t+τ) l) - axis τ = tx t (ray G 0 (reset d g a l τ) t).1 := by
  have hl := (h.before rim).le
  have hc := h.profile.point d (h.after (hl.trans hτ))
  rw [← sweep_fst, h.home (hl.trans hs), ← hc.atTime (h.after (hl.trans hs)),
    ← ht.ray_eq, zero_add, reset, ← pRay_fst, pRay_normed, pRay_fst,
    sub_eq_iff_eq_add, axis, tx_shift, Sky.atTime, Flight.sky_t]; rfl

lemma Deck.line (D : Deck) (r t : ℝ) :
    (finalDir D.g D.d t).1 = tx t (ray D.old r (finalDir D.g D.d r).phase t).1 := by
  rw [← pRay_fst, (D.laws.final _).pRay]; simp [Sky.phase, finalDir]

lemma Deck.deriv_final (D : Deck) (t : ℝ) :
    deriv (fun s ↦ (finalDir D.g D.d s).1) t = pace D.old (finalDir D.g D.d t) := by
  rw [funext (D.line t), ((D.laws.final _).through t t).lives.base_deriv.deriv,
    ← D.line t, ray_self]; rfl

lemma Deck.Site.reset_strong (h : D.Site a a') (hs : D.Smooth)
    {l' : Hy (V 3)} (hl : Near (𝓝 0) l') {τ : Hy ℝ}
    (he : Ev (∃ n : ℤ, τ = Cyl.shift (n * D.p))) (hτ : Near atTop τ) (t : ℝ) :
    Strong D.k (fun s ↦ Shooting.map D.now a' (tx (s+τ) l') - axis τ)
      (fun s ↦ (finalDir D.g D.d s).1) t := by
  obtain ⟨n, hn⟩ := ev_exists.mp he
  have hk : Near atTop n := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hn, hτ.ev (eventually_gt_atTop (Cyl.shift (b * D.p)))] with _ hx ht
    rw [hx] at ht
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh.le (Int.natCast_nonneg D.p)
    exact not_lt_of_ge (mul_le_mul_of_nonneg_right
      (Int.cast_le.mpr hh') (Real.log_pos (by norm_num)).le) ht
  have hr : Near (𝓝 (finalDir D.g D.d 0).phase) (reset D.d D.g' a' l' τ) :=
    D.steady.sink h.base.safe.safe (h.roll_near hl) D.d n hk
      ((Near.const _).congr (hn.mono fun hi ↦ (sub_eq_zero.mpr hi).symm))
  have hi := Strong.id (k := D.k) (x := t)
  have hc := (Strong.const (Near.const (0 : ℝ))).pair ((Strong.const hr).pair hi)
  have hw := hi.tx (hc.post (hs.strong_ray ((D.laws.final _).through 0 t))).fst
  refine hw.congr ?_ (Eventually.of_forall (D.line 0))
  intro s hs'
  have hr' := h.stamp_near hl
  filter_upwards [h.pad hl, D.period he, finite_lt hr' hτ, finite_lt hr' (hs'.tendsto.add_atTop hτ)]
    with _ hp he' hτ' hs'' using reset_ray hp he' hτ'.le hs''.le

lemma jet_pre {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {k : ℕ}
    (L : E →L[ℝ] F) {f : Hy (F → H)} {x : Hy E} {A : Hy ℝ} (h : JetAt .base k A f (L x)) :
    JetAt .base k A (fun y ↦ f (L y)) x := by
  have hb := (Budget.bound_base.mp h.bound).const_mul (max 1 ‖L‖ ^ k)
  refine .of_bound (Budget.bound_base.mpr hb) ?_
  filter_upwards [h.cd] with _ hi
  exact ⟨hi.comp x L.contDiff.contDiffAt, jnorm_comp_clm _ hi⟩

private def deskMap : V 4 ≃L[ℝ] Desk × ℝ :=
  (txCLE 3).symm.trans <| (ContinuousLinearEquiv.prodComm ℝ ℝ (V 3)).trans <|
    desk.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

private lemma desk_cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (f : Desk × ℝ → F) {x : V 4}
    (h : ContDiffAt ℝ ∞ (fun y ↦ f (deskMap y)) x) :
    ContDiffAt ℝ k f (deskMap x) := by
  rw [← deskMap.symm_apply_apply x] at h
  simpa using (h.of_le (cast_inf k)).fun_comp (deskMap x) deskMap.symm.contDiff.contDiffAt

lemma finite_or_huge {r s : Hy ℝ} (hr : Near (𝓝 t) r) (hrs : Ev (r ≤ s)) :
    (∃ u, t ≤ u ∧ Near (𝓝 u) s) ∨ Near atTop s := by
  refine or_iff_not_imp_left.mpr <| fun hf ↦ tendsto_atTop.2 (fun b ↦ ?_)
  change Ev (b ≤ s)
  by_contra he
  have hc : Ev (s ∈ Icc (t-1) b) := by
    filter_upwards [(Near.const _).ev_lt hr (sub_one_lt t), hrs, ev_not.mpr he]
      with _ h h' h'' using ⟨h.le.trans h', le_of_not_ge h''⟩
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_near hc
  exact hf ⟨_, hr.le hu hrs, hu⟩

lemma one_exp {C : ℝ} {τ : Hy ℝ} (hc : 0 ≤ C) (hτ : Ev (0 ≤ τ)) :
    (1 : Hy ℝ) ≲ Real.exp (C * τ) :=
  Bound.of_le (.of_forall zero_le_one) (hτ.mono fun hi ↦ Real.one_le_exp (mul_nonneg hc hi))

/-- Exponential price of the long haul. -/
lemma Deck.Site.wage [Shooting.API] (h : D.Site a a') (hs : D.Smooth)
    {j C} (hh : Shooting.High j C) (hj : j+5 ≤ D.m)
    {τ : Hy ℝ} (hτ : Ev (0 ≤ τ)) {y : Hy (V 4)}
    (hl : Near (𝓝 0) (sp y)) (he : Ev (stamp D.now a' (sp y) ≤ y 0))
    (r : ℝ) (hr : Ev (y 0 ≤ r + τ)) :
    JetAt .base j (Real.exp (C * τ)) (Shooting.map D.now a') y ∧
    JetAt .base j (Real.exp (C * τ)) (charge D.now a') y := by
  rcases finite_or_huge (h.stamp_near hl) he with ⟨t, hlt, ht⟩ | ht
  · have hk : j ≤ D.k := by unfold Deck.k; omega
    have hy : Near (𝓝 (axis t)) y := by simpa [axis] using near_tx ht hl
    have hm := h.base.lt.le.trans hlt
    have hb := Budget.bound_base.mpr (one_exp hh.1.le hτ)
    exact ⟨(((h.strong_map hs hm).of_le hk).rich hy).jet.mono hb,
      (((h.strong_charge hs hm).of_le hk).rich hy).jet.mono hb⟩
  have hd : Near (𝓝 0) (desk (sp y)) := by
    simpa using hl.map_nhds desk.continuous.continuousAt
  have high := hh.2 hj D.course D.cd D.drift hs h.base.safe h.near hd ht
  have hb : Real.exp (C * y 0) ≲ Real.exp (C * τ) := by
    apply Bound.of_at (Real.exp (C * r))
    filter_upwards [hr] with _ hi
    rw [Real.abs_exp, Real.abs_exp, ← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hh.1.le)
  have hout : JetAt .base j (Real.exp (C * τ)) (Shooting.outward D.now a') (deskMap y) := by
    refine ⟨?_, Budget.bound_base.mpr (high.1.trans hb)⟩
    filter_upwards [h.pad hl, he, hs.cd, h.cd hs hl] with _ hp hi hg hc
    have hf := hp.clear ((hp.before rim).le.trans hi)
    rw [tx_sp] at hf
    exact desk_cd _ (hf.cd hg hc)
  have hsrc : JetAt .base j (Real.exp (C * τ)) (Shooting.sender D.now a') (deskMap y) := by
    refine ⟨?_, Budget.bound_base.mpr (high.2.trans hb)⟩
    filter_upwards [h.air hs hl, he] with _ hb' hi
    have hf := hb'.2.cd_src _ hi
    rw [tx_sp] at hf
    exact desk_cd _ hf
  exact ⟨(jet_pre deskMap.toContinuousLinearMap hout).fst,
    jet_pre deskMap.toContinuousLinearMap hsrc⟩

lemma axis_wage {τ : Hy ℝ} (hτ : Ev (0 ≤ τ)) {C : ℝ} (hc : 0 < C) :
    ‖axis τ‖ ≲ Real.exp (C * τ) := by
  apply Bound.of_at C⁻¹
  filter_upwards [hτ] with _ hi
  rw [abs_norm, Real.abs_exp, axis, norm_tx, norm_zero, Real.norm_of_nonneg hi,
    max_eq_left hi, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact (lt_add_one _).le.trans (Real.add_one_le_exp _)

def emit (τ : ℝ) (z : Dial × ℝ) : V 4 := tx (z.2 + τ) z.1.1

lemma emit_cd (τ) : ContDiff ℝ ∞ (emit τ) :=
  (contDiff_snd.add contDiff_const).tx contDiff_fst.fst

lemma jet_emit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : Hy ℝ} {k : ℕ} {A : Hy ℝ} {f : Hy (V 4 → F)} {z : Hy (Dial × ℝ)}
    (h : JetAt .base k A f (emit τ z)) :
    JetAt .base k A (fun y ↦ f (emit τ y)) z := by
  let L : Dial × ℝ →L[ℝ] V 4 :=
    (txCLE 3).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (.fst ℝ _ _)))
  have he (t) (y : Dial × ℝ) : emit t y = axis t + L y := by
    rw [add_comm (axis t)]; exact (tx_shift ..).symm
  simp_rw [he] at h ⊢
  exact jet_pre L (JetAt.comp_add_left _ h)

lemma Station.deriv_map (h : Station p d g a) (ht : edge G a ≤ t) :
    deriv (fun s ↦ Shooting.map G a (axis s)) t = pace G (sweep G a (axis t)) := by
  have hl := (h.pad.through (h.from_rim.trans ht)).lives
  simp_rw [← sweep_fst, axis, sweep_tx]
  exact hl.base_deriv.deriv

lemma Strong.near_path {f : Hy (ℝ → V 4)} {f₀ : ℝ → V 4}
    {k : ℕ} (h : Strong k f f₀ t) (hk : 1 ≤ k) {s : Hy ℝ} (hs : Near (𝓝 t) s)
    {v : V 4} (hv : deriv f₀ t = v) :
    Near (𝓝 (f₀ t)) (f s) ∧ Near (𝓝 v) (deriv f s) := by
  rw [← hv]
  exact ⟨h.near hs, ((h.diff (j := 0) hk).clm_apply (.const (Near.const 1))).near hs⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
