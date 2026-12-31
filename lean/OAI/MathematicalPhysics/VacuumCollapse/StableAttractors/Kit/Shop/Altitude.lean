module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Hops
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindCompare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.AtlasAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows

/-!
# Comoving altitude

This blows up the deep past of launches, at the comoving scale for
each launch. The exponential dial turns *down* going into the past.
`Band` is a fixed annulus. Nonprinting casts have altitude profiles
(`Level`): after aligning and centering, their point in the cross-section
is obtained by applying the dial to some v in the Band; deep enough,
the lateral projection of v alone is still in the Band.
(Aligned offset = `field`; `axis` is zero offset.)

Think of `x =ₚ dial f (s - u) v` as reading a datum (`v` at
time `u`) in the zoom at `s` -- up to power error. Compare two
readings at the same datum: when both in Band, `Rapid.ages`
shows the two zooms are comparable. `retick`: tiny errors in
the time of the datum do not matter. Use three ways:

* live encounters (`Level.near`; datum is one of the two aligned
  offsets);
* angular label comparison (`label_test` in `Contests`);
* comoving meetings (`mimic_y`).

Results:

* `depth_law`: on live parts of the casts, both dial directions cost
  subpower. Close encounters require comparable altitudes, hence ages
  within a small fraction of the (very long) period. For printing
  vs deep nonprinting, see `narrow_cut`, using the special angular
  restriction on printing.
* This also finishes `wiring`, via `Hops`, and gives `census`.
* `Light.fades`: on dead parts, the lateral projection in the zoom
  agrees in residue with the angular label. From study of a limiting
  launch in the wide zoom (found in `Light.anchor`).
* `mimic_y`: even in the dead part `Rapid.ratio` compares the
  two readings; this yields an angular label match if two nonprinters
  have a common comoving meeting at dead depth.
* Next: `Tracks` for traffic and `Swivel` for ruling freedom.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped EvRW Tactic.Generic VDom
open Ep Wedge Passage

/-- Stage to apply Wedge winds and depth analysis. -/
class Aero [Epoch] : Prop extends Studio where
  good : Source.Good cfg rates
  winds : Ev station.Winds
  echo_period : Ev (station.L = Δ)
  lip (x y : ℋ (X 4)) : station.orbit.phi x - station.orbit.phi y ≲ₒ ‖x - y‖
  back (x y : ℋ (X 4)) : station.orbit.psi x - station.orbit.psi y ≲ₒ ‖x - y‖
  speed : Ev (station.wideZoom.b = rates)
  follows (j : ℋ ℤ) : Zoom.FollowsZoom station.wideZoom (mark j) flatStation.wideZoom
  ink : ∃ C : ℝ, 0 < C ∧ Ev (InkGood C)

theorem Aero.usually : Usually Aero := by
  generic[9] ep =>
    have : Material := demand% Material.usually
    have : Studio := ⟨demand% atlas⟩
    obtain ⟨C, g⟩ := (demand% rims).point
    refine ⟨demand% rates_good, demand% station_winds, demand% station_period, ?_, ?_,
      demand% station_rates, demand% station_wideZoom, demand% ink_good⟩
    · intro x y
      refine ⟨C, ?_⟩; evt [g]
      rw [abs_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact (g.fits g.station_near).lip x y
    · intro x y
      refine ⟨C, ?_⟩; evt [g]
      rw [abs_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact (g.fits g.station_near).inv_lip x y

/-! ## Dial comparison

A `Span` allows paying for either dial direction. At dead
depth, pay only for turning down; in fact decay by a positive power.
-/

variable {s t u : ℋ ℝ}

section Dial
variable {b C : ℝ}

theorem span_exp : Span K.g s t ↔ K.Mag 0 (Real.exp (t - s)) := by
  constructor
  · intro h
    have e : Ev (Real.exp (t - s) * Real.exp (s - t) = 1) := by
      evt []; rw [← Real.exp_add]; simp
    vdom [h.can_pay .refl, h.symm.can_pay .refl, e]
  · intro h c _
    apply Scale.Bd.zero_iff.mp
    simpa only [abs_zero, mul_zero] using (h.exp_abs.exp_mul c).bd

theorem span_price (p : 0 < b) : Span K.g s t ↔ K.Mag 0 (Real.exp (b * (t - s))) := by
  rw [span_exp]
  constructor
  · intro h
    simpa only [mul_zero] using h.exp_mul b
  · intro h
    simpa only [mul_zero, inv_mul_cancel_left₀ p.ne'] using h.exp_mul b⁻¹

theorem span_log (h : Span K.g s t) : Ev (|t - s| ≤ Real.log K.val) := by
  simpa only [zero_mul, sub_zero, one_mul] using Scale.mag_exp_iff.mp (span_exp.mp h) 1 one_pos

theorem price_cap (h : Ev (t ≤ C)) (p : 0 < b) : Real.exp (b * t) ≲ₚ 1 := by
  apply Gauge.Dom.of_ordinary
  refine ⟨Real.exp (b * C), ?_⟩
  evt [h]
  simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.abs_exp, Real.exp_le_exp]
    using mul_le_mul_of_nonneg_left h p.le

theorem price_fade (h : Ev (t - s ≤ C)) (d : ¬ Span K.g s t) (p : 0 < b) :
    Real.exp (b * (t - s)) ≺ₚ 1 := by
  rw [span_price p] at d
  vdom [d, price_cap h p]

open Filter in
theorem dive (h : Ev (t - s ≤ C)) (d : ¬ Span K.g s t) : StableAttractors.Follows (t - s) atBot := by
  have k := (price_fade h d one_pos).cv
  simp only [one_mul] at k
  exact tendsto_atBot.mpr fun a =>
    (k.ev (ge_mem_nhds (Real.exp_pos a))).mono fun g => Real.exp_le_exp.mp g

variable {n : ℕ}

def dial (f : X n) (t : ℝ) (x : X n) : X n := fun i => Real.exp (f i * t) * x i

section
variable (f : X n) (s t : ℝ) (x : X n)

@[simp] theorem dial_zero : dial f 0 x = x := by ext; simp [dial]
@[simp] theorem dial_origin : dial f t 0 = 0 := by ext; simp [dial]

theorem dial_dial : dial f s (dial f t x) = dial f (s + t) x := by
  ext; simp [dial, mul_add, Real.exp_add, mul_assoc]

end

variable {f : X n} {x y v : ℋ (X n)}

/-- Budget for a dial turn. -/
def Fund (f : X n) (t : ℋ ℝ) :=
  ∀ i, Real.exp (f i * t) ≲ₚ 1

theorem span_fund (h : Span K.g s t) (f : X n) : Fund f (t - s) :=
  fun _ => h.can_pay (by vdom)

theorem Fund.diff [NeZero n] (g : Fund f t) :
    dial f t x - dial f t y ≲ₚ ‖x - y‖ := by
  apply pi_dom; intro i
  obtain ⟨k, e⟩ := Ev.exists_const i
  evrw [e]
  have h : (x - y) k ≲ₚ ‖x - y‖ := proj_dom Gauge.Dom.self_norm _
  simp only [Pi.sub_apply] at h
  simp only [Pi.sub_apply, dial, ← mul_sub]
  vdom [h, g k]

theorem Fund.close [NeZero n] (g : Fund f t) (e : x =ₚ y) :
    dial f t x =ₚ dial f t y :=
  upTo_iff.mpr (e.tiny.norm.smaller g.diff)

/-- Separation with a margin in norm passes through residue agreement. -/
theorem margin {X : Type*} [NormedAddCommGroup X] {x y : ℋ X} {a b : ℝ}
    (e : x =ₚ y) (p : a < b) : Ev (‖x‖ ≤ a → ‖y‖ < b) := by
  have m : ‖(0 : X)‖ < b - a := by simp [p]
  have g : Ev (‖y - x‖ < b - a) := e.symm.tiny.cv.norm.eventually (gt_mem_nhds m)
  evt [g]
  intro h
  exact (sub_lt_sub_iff_right _).mp
    (((norm_sub_norm_le y x).trans_lt g).trans_le (sub_le_sub_left h b))

variable [Epoch]

abbrev Band (x : ℋ (X n)) := Ev (‖x‖ ∈ Set.Icc design.B⁻¹ design.B)

theorem Band.bound (a : Band x) : x ≲ₒ 1 := by
  have e : Ev (‖x‖ ≤ design.B) := a.mono fun g => g.2
  vdom [e]

theorem retick (h : Band x) (e : x =ₚ dial f (u - s) y) (d : s =ₚ t) :
    x =ₚ dial f (u - t) y := by
  -- Smooth at dial setting zero. Make just the correction s - t.
  obtain ⟨z, cz⟩ := h.bound.exists_cv
  have reg : ContDiffAt ℝ 1 (fun p : ℝ × X n => dial f p.1 p.2) (0, z) := by
    unfold dial
    fun_prop
  have k : s - t =ₚ (0 : ℋ ℝ) := by simpa using d.sub (UpTo.refl (x := t))
  have a := (k.prod e.symm).tiny
  have c : Cv ((0 : ℝ), x) (0, z) := tendsto_const_nhds.prodMk_nhds cz
  have g := post_lip c (cv_offset c a) reg reg.continuousAt
  have w := (a.norm.smaller g.of_ordinary).upTo.symm
  simpa only [dial_zero, dial_dial, sub_add_sub_cancel'] using w

/-- So fast as to be enormous already on the comparison window. -/
structure Rising (r : ℝ) : Prop where
  pos : 0 < r
  large : design.B ^ 5 ≤ Real.exp (r * (Δ / 100))

theorem Rising.mono {a b : ℝ} (h : Rising a) (p : a ≤ b) : Rising b :=
  ⟨h.pos.trans_le p, h.large.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right p (div_nonneg Δ_pos.le (by norm_num))))⟩

def Rapid (f : X n) := ∀ i, Rising (f i)

theorem Rapid.cap (g : Rapid f) (h : Ev (t ≤ C)) : Fund f t :=
  fun i => price_cap h (g i).pos

theorem Rapid.fade [NeZero n] (g : Rapid f) (h : Band x)
    (c : Ev (t - s ≤ C)) (d : ¬ Span K.g s t) :
    dial f (t - s) x =ₚ (0 : ℋ (X n)) := by
  rw [upTo_iff]
  simp only [sub_zero]
  apply Strict.pi; intro i
  obtain ⟨k, e⟩ := Ev.exists_const i
  evrw [e]
  change Real.exp (f k * (t - s)) * x k ≺ₚ 1
  vdom [price_fade c d (g k).pos, proj_dom h.bound k]

variable [Aero]

theorem B_inv : 0 < design.B⁻¹ := inv_pos.mpr B_pos
theorem B_big : 1 < design.B := by linarith [large]

theorem Band.far (a : Band x) : ¬ x =ₚ (0 : ℋ (X n)) := by
  have e : Ev (design.B⁻¹ ≤ ‖x‖) := a.mono fun g => g.1
  vdom [e, B_inv]

theorem Rapid.off [NeZero n] (g : Rapid f) (h : Band x) (c : Ev (t - s ≤ C)) :
    (¬ dial f (t - s) x =ₚ (0 : ℋ (X n))) ↔ Span K.g s t := by
  refine ⟨fun w => Classical.byContradiction fun d => w (g.fade h c d), fun m z => ?_⟩
  apply h.far
  simpa only [dial_dial, sub_add_sub_cancel, sub_self, dial_zero, dial_origin]
    using (span_fund m.symm f).close z

theorem Rising.small (g : Rising b) {r : ℝ} (e : r ≤ -(Δ / 100)) :
    Real.exp (b * r) ≤ (design.B ^ 5)⁻¹ := by
  rw [← inv_le_inv₀ (inv_pos.mpr (pow_pos B_pos 5)) (Real.exp_pos _), inv_inv, ← Real.exp_neg,
    ← mul_neg]
  exact g.large.trans <| Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_neg.mpr e) g.pos.le)

namespace Rapid
variable (g : Rapid f)
include g

/-- Zooming down `Δ/100` or further from within the relaxed outer radius cannot
reach a point on or outside the inner boundary (even in residue). -/
theorem too_far (min : Ev (design.B⁻¹ ≤ ‖x‖)) (max : Ev (‖y‖ ≤ design.B ^ 3))
    (d : Ev (t ≤ -(Δ / 100))) (e : x =ₚ dial f t y) : False := by
  have r : design.B ^ 3 / design.B ^ 5 < design.B⁻¹ := by
    rw [← one_div, div_lt_div_iff₀ (pow_pos B_pos 5) B_pos, ← pow_succ, one_mul]
    exact pow_lt_pow_right₀ B_big (by decide)
  apply Ev.const_iff.mp
  evt [min, max, d, margin e.symm r] with m M d w
  apply not_lt.mpr m
  apply w
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (pow_pos B_pos _).le (pow_pos B_pos _).le)]
  intro i
  rw [dial, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_inv_mul]
  exact mul_le_mul ((g i).small d) ((norm_le_pi_norm y i).trans M)
    (norm_nonneg _) (inv_nonneg.mpr (pow_pos B_pos _).le)

/- Two readings of a common datum `v` at time `u`. -/

variable [NeZero n] (readX : x =ₚ dial f (s - u) v) (readY : y =ₚ dial f (t - u) v)
include readX readY

omit [Aero] in
/-- Switch to first zoom; only compare in the direction we can pay for. -/
theorem ratio (c : Ev (s - t ≤ C)) : x =ₚ dial f (s - t) y := by
  have e := (g.cap c).close readY
  simp only [dial_dial, sub_add_sub_cancel] at e
  exact readX.trans e.symm

theorem half (h : Band x) (k : Band y) : Ev (-(Δ / 100) < s - t) := by
  by_contra n
  have d : Ev (s - t ≤ -(Δ / 100)) := (Ev.not_iff.mpr n).mono fun p => le_of_not_gt p
  have r : design.B ≤ design.B ^ 3 := le_self_pow₀ B_big.le (by decide)
  exact g.too_far (h.mono fun x => x.1) (k.mono fun x => x.2.trans r) d (g.ratio readX readY d)

/-- Two zooms reading a common datum in band cannot differ too much. -/
theorem ages (h : Band x) (k : Band y) : Ev (|s - t| < Δ / 100) := by
  evt [g.half readX readY h k, g.half readY readX k h] with l r
  exact abs_lt.mpr ⟨l, by simpa only [neg_sub] using (neg_lt.mp r)⟩

end Rapid

end Dial

variable [Epoch] [Aero]

/-! Spatial and lateral rates -/

def fast := rates.κ
def slow : X 2 := rates.b
def pace : X 3 := X.cons fast slow
def diff : X 2 := fun i => fast - slow i

theorem fast_pos : 0 < fast := Aero.good.pos

theorem slow_short (i) : slow i < fast / 2 := by
  rw [div_eq_inv_mul, ← div_lt_iff₀ fast_pos]
  exact (Aero.good.weights i).2.trans (by norm_num)

theorem rapid_slow : Rapid slow := by
  intro i
  refine ⟨(div_pos_iff_of_pos_right fast_pos).mp (Aero.good.weights i).1, ?_⟩
  have h := Material.flat.long.slow i
  rw [Material.period, mul_div_assoc] at h
  exact (pow_le_pow_right₀ B_big.le (show 5 ≤ 100 by decide)).trans h.le

theorem fast_rises : Rising fast :=
  (rapid_slow 0).mono ((slow_short 0).le.trans (half_le_self fast_pos.le))

theorem rapid_pace : Rapid pace :=
  Fin.cases fast_rises rapid_slow

theorem rapid_diff : Rapid diff :=
  fun i => (rapid_slow i).mono (by unfold diff; linarith [slow_short i])

omit [Aero] in
theorem tail_dial (t : ℝ) (x : X 3) :
    X.tail (dial pace t x) = dial slow t (X.tail x) := by
  ext; simp [dial, pace, X.tail]

theorem adil_eq (u t : ℝ) (x : X 2) :
    adil rates (depth rates u t) x = dial slow (t - u) x := by
  ext i
  have ne : rates.κ ≠ 0 := fast_pos.ne'
  simp [adil, depth_rpow, αs, ne, dial, slow]

theorem dil_eq (u t : ℝ) (x : X 3) :
    dil rates (depth rates u t) x = dial pace (t - u) x := by
  have e : X.tail (dil rates (depth rates u t) x) = X.tail (dial pace (t - u) x) := by
    rw [tail_dil, adil_eq, tail_dial]
  ext i
  refine Fin.cases ?_ (fun j => congrFun e j) i
  rw [dil_first]; rfl

/-- Lateral restriction on displacements along a printing ray. -/
def Narrow (y : X 3) : Prop := ‖X.tail y‖ ≤ design.B * |y 0|

omit [Aero] in
theorem narrow_dial {y : X 3} (h : Narrow y) (t : ℝ) :
    let z := Real.exp (fast * t) • X.tail y
    X.tail (dial pace t y) = dial diff (-t) z ∧ ‖z‖ ≤ design.B * |(dial pace t y) 0| := by
  constructor
  · rw [tail_dial]
    ext i
    simp only [dial, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add, diff]
    rw [mul_neg, sub_mul, neg_sub, sub_add_cancel]
  · change _ ≤ design.B * |Real.exp (fast * t) * y 0|
    rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The printing cut. If a comoving point in-band agrees with a
comoving reading of a narrow displacement, the depth can't be too great
(provided its lateral part stays in-band at depth). -/
theorem narrow_cut {x y : ℋ (X 3)} (h : Band x)
    (back : Ev (Real.exp (fast * t) ≤ design.B⁻¹ → design.B⁻¹ ≤ ‖X.tail x‖))
    (k : Ev (Narrow y)) (e : x =ₚ dial pace (-t) y) :
    Ev (-(Δ / 100) < t) := by
  by_contra n
  have d : Ev (t ≤ -(Δ / 100)) := (Ev.not_iff.mpr n).mono fun a => le_of_not_gt a
  -- In the reading, the lateral part still has an extra shrinking factor.
  have data := k.mono fun k => narrow_dial k (-t)
  simp only [neg_neg, Ev.and_iff] at data
  refine rapid_diff.too_far ?_ ?_ d (e.tail.trans (.of_eq data.1))
  · evt [back, d]
    exact back ((fast_rises.small d).trans (inv_anti₀ B_pos
      (le_self_pow₀ B_big.le (by decide))))
  · evt [data.2, h, margin e (lt_self_pow₀ B_big (show 1 < 2 by decide))] with b h m
    rw [pow_succ']
    exact b.trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm _ _).trans (m h.2).le) B_pos.le)

/-! ## Altitude profiles

Aligned offset `field`, in coordinates centered on the axis.
-/

def field [Cur] (x : X 4) := X.tail (station.orbit.psi x) - Cyl.focus

abbrev axis [Cur] := station.orbit.ray

omit [Aero] in
theorem axis_time [Cur] (t : ℝ) : axis t 0 = t := rfl

theorem field_lip (x y : ℋ (X 4)) : field x - field y ≲ₒ ‖x - y‖ := by
  simp only [field, sub_sub_sub_cancel_right, ← X.tail_sub]
  exact tail_dom (Aero.back x y)

theorem field_close {x y : ℋ (X 4)} (e : x =ₚ y) : field x =ₚ field y :=
  (e.tiny.norm.smaller (field_lip x y).of_ordinary).upTo

theorem phi_close {x y : ℋ (X 4)} (e : x =ₚ y) :
    station.orbit.phi x =ₚ station.orbit.phi y :=
  (e.tiny.norm.smaller (Aero.lip x y).of_ordinary).upTo

theorem of_field {x y : ℋ (X 4)} (t : x 0 =ₚ y 0) (e : field x =ₚ field y) :
    x =ₚ y := by
  have inv (x : ℋ (X 4)) : x =ₚ station.orbit.phi (X.cons (x 0) (field x + Cyl.focus)) := by
    refine .of_eq ?_
    evt [Aero.winds] with h
    rw [field, sub_add_cancel]
    change x = station.orbit.phi (X.cons (station.orbit.psi x 0) _)
    rw [X.cons_tail]
    exact (h.charted.right x).symm
  exact (inv x).trans ((phi_close (t.cons (e.add .refl))).trans (inv y).symm)

theorem axis_close (e : t =ₚ s) : axis t =ₚ axis s :=
  phi_close (e.cons .refl)

theorem axis_zero : Ev (∀ t, field (axis t) = 0) := by
  evt [Aero.winds] with h
  intro t
  have inv : station.orbit.psi (axis t) = X.cons t Cyl.focus := h.charted.left (X.cons t Cyl.focus)
  rw [field, inv, X.tail_cons, sub_self]

theorem axis_iff (x : ℋ (X 4)) : x =ₚ axis (x 0) ↔ field x =ₚ (0 : ℋ (X 3)) := by
  have z : field (axis (x 0)) =ₚ (0 : ℋ (X 3)) := .of_eq (axis_zero.mono fun f => f _)
  exact ⟨fun e => (field_close e).trans z, fun e => of_field .refl (e.trans z.symm)⟩

/-- Profile for a point `x` away from the axis in its zoom (reference
`u`, comoving coordinate `v`). Time ahead is bounded and the lateral
projection of `v` is off-axis when time far behind. -/
structure Level (x : ℋ (X 4)) (u : ℋ ℝ) (v : ℋ (X 3)) : Prop where
  band : Band v
  back : Ev (Real.exp (fast * (x 0 - u)) ≤ design.B⁻¹ → design.B⁻¹ ≤ ‖X.tail v‖)
  read : Ev (v = dial pace (u - x 0) (field x))
  upper : Ev (x 0 - u ≤ Δ / 100)

/-- Data of an event `x` with reference time `u`. Either it has
nonvanishing altitude (in its comoving zoom), or it's young and satisfies
the lateral restriction (the printing case). -/
def Height (x : ℋ (X 4)) (u : ℋ ℝ) :=
  (∃ v, Level x u v) ∨ (Young (x 0) u ∧ Ev (Narrow (field x)))

section
variable {x y : ℋ (X 4)} {v : ℋ (X 3)}

omit [Aero] in
theorem Level.pos (h : Level x u v) : Ev (field x = dial pace (x 0 - u) v) := by
  evt [h.read] with r
  rw [r, dial_dial, sub_add_sub_cancel, sub_self, dial_zero]

theorem Level.awake (h : Level x u v) :
    (¬ x =ₚ axis (x 0)) ↔ Span K.g u (x 0) := by
  rw [axis_iff]
  evrw [h.pos]
  exact rapid_pace.off h.band h.upper

theorem Level.near (h : Level x u v) (m : Span K.g u (x 0)) (g : Height y t) (e : x =ₚ y) :
    Ev (|u - t| ≤ Δ / 4) := by
  -- At span cost, even y gives the right reading.
  have r : v =ₚ dial pace (u - x 0) (field y) :=
    (.of_eq h.read : v =ₚ _).trans ((span_fund m.symm pace).close (field_close e))
  rcases g with ⟨_, z⟩ | ⟨a, b⟩
  · have s := rapid_pace.ages (retick h.band r (e.proj 0)) (.of_eq z.read) h.band z.band
    exact s.mono fun p => p.le.trans (by linarith only [Δ_pos])
  · have s := narrow_cut h.band h.back b (by simpa only [neg_sub] using r)
    evt [a, s, h.upper, tight (e.proj 0) tau_pos] with a l w skew
    exact (chain (rev (abs_le.mpr ⟨l.le, w⟩)) (chain skew.le a)).trans
      (by linarith only [huge, Δ_pos])

theorem Height.near (h : Height x u) (g : Height y t)
    (m : Span K.g u (x 0)) (n : Span K.g t (y 0)) (e : x =ₚ y) :
    Ev (|u - t| ≤ Δ / 4) := by
  rcases h with ⟨_, a⟩ | a
  · exact a.near m g e
  rcases g with ⟨_, b⟩ | b
  · simpa only [abs_sub_comm] using b.near n (.inr a) e.symm
  exact a.1.sync b.1 (e.proj 0)

end

/-! Samples -/

open Ray

/-- Aligned cylinder offset at time t is the redilated comoving sample. -/
theorem position :
    Ev (∀ (u : ℝ) (z : Phase 3) (t : ℝ),
      (station.wideZoom.sample u u z t).1 =
        dial pace (u - t) (field (event t (flow stationI 0 u t z)))) := by
  evt [Aero.speed] with g
  intro u z t
  rw [Zoom.sample, Zoom.read, g, ← dil_eq, ← depth_inv]
  rfl

variable {a : ℋ Knot}

theorem Ripe.band (h : Ripe a) : Band (field a.pt) := by
  evt [h.facts, tube, position] with h T pos
  have D := T.ok.corridor
  obtain ⟨p, g⟩ := D.nonempty a.pt h.region
  have ne : p ≠ 0 := fun z => D.ne _ h.region (z ▸ g)
  let z := (X.tail a.pt, face p)
  have unit : freq z = 1 := len_face ne
  have pt : event a.t z = a.pt := X.cons_tail _
  have q : design.Admits (event a.t z) z.2 := by
    rw [pt]
    exact .inl (subset_closure ⟨h.region, D.smul h.region g (by positivity)⟩)
  have b := (T.run _ _ unit q).bounds _ (h.escape unit rfl).1.lt.le
  have e := pos a.t z a.t
  rw [flow_self, pt, sub_self, dial_zero] at e
  rw [← e]
  exact ⟨b.1, b.2.1⟩

theorem Ripe.level (h : Ripe a) : Level a.pt a.t (field a.pt) where
  band := h.band
  read := by evt []; simp [Knot.t]
  back := by
    evt []
    simp only [Knot.t, sub_self, mul_zero, Real.exp_zero]
    exact fun g => ((inv_lt_one_of_one_lt₀ B_big).not_ge g).elim
  upper := by evt []; rw [Knot.t, sub_self]; linarith [Δ_pos]

variable {c d : ℋ Cast}

abbrev Plain (c : ℋ Cast) := Ev (¬ c.Printing)

theorem live (h : Cast.Here c t) : Cast.Live c t ↔ Span K.g c.u t := by
  rw [span_price fast_pos]
  exact ⟨fun g => g.mag, fun m => ⟨h, m⟩⟩

theorem lit_span (h : Cast.Live c t) : Span K.g c.u t := (live h.toHere).mp h

namespace Light
variable (h : Light c)
include h

theorem finish : Ev (c.finish ≤ c.u + design.B) := by
  evt [h.flight, h.launch] with f g
  exact (f.knot.escape f.unit g).2

theorem level (np : Plain c) (fin : Ev (t ≤ c.finish)) :
    Level (c.pt t) c.u (c.sample t).1 where
  band := by
    evt [np, fin, h.flight] with n f g
    have z := (g.run n).bounds _ f
    exact ⟨z.1, z.2.1⟩
  back := by
    evt [np, fin, h.flight, Aero.speed] with n f g k
    have z := ((g.run n).bounds _ f).2.2.1
    rw [k] at z
    exact z
  read := by evt [position]; exact position c.u c.z t
  upper := by
    evt [fin, h.finish] with f g
    change t - c.u ≤ _
    linarith only [f, g, Δ_huge, tau_pos, Δ_pos]

end Light

omit [Aero] in
theorem light (h : Cast.Here c t) : Light c := h.ok

omit [Aero] in
theorem finish (h : Cast.Here c t) : Ev (t ≤ c.finish) := h.has.mono fun g => g.finish

theorem level (h : Cast.Here c t) (np : Plain c) :
    Level (c.pt t) c.u (c.sample t).1 :=
  (light h).level np (finish h)

/-! Printing arrivals -/

variable {p : ℋ Port} {i j : ℋ ℤ} {z : ℋ Bool}

def stampTime [Cur] (z : Bool) (i : ℤ) := printTime z + mark i

theorem print_axis : Ev (∀ z i, nominal (.print z) i = axis (stampTime z i)) := by
  evt [Aero.winds, Aero.echo_period] with g per
  intro z i
  have r := (g.echo.zsmul i).chart (X.cons (printTime z) Cyl.focus)
  rw [per, ← X.cons_add, add_zero] at r
  exact r.symm

theorem stamp_anchor (z : ℋ Bool) (i : ℋ ℤ) : Young (stampTime z i) (tick i) := by
  obtain ⟨C, p, g⟩ := Aero.ink
  evt [g]
  obtain ⟨a, b⟩ := g.short z
  apply to_brief
  rw [stampTime, tick, add_sub_add_right_eq_sub]
  rwa [abs_of_pos ((inv_pos.mpr p).trans_le a)]

structure Print (c : ℋ Cast) (p : ℋ Port) (i : ℋ ℤ) (z : ℋ Bool) : Prop where
  stem : Ev (c = .stem p i)
  prints : Ev (board.Prints p z)

omit [Aero] in
theorem print_case (h : Ev c.Printing) : ∃ p i z, Print c p i z := by
  simp only [Cast.Printing, Board.Printing, Ev.exists_iff, Ev.and_iff] at h
  obtain ⟨p, i, a, z, b⟩ := h
  exact ⟨_, _, _, a, b⟩

namespace Print

variable (g : Print c p i z)
include g

/-- At a printable point: young and in a narrow cone with vertex at
the prescribed print event. -/
theorem secant (h : Cast.Here c t) :
    Ev (Brief t c.u ∧ Narrow (field (c.pt t)) ∧
      |t - stampTime z i| ≤ design.B * |field (c.pt t) 0|) := by
  evt [h.has, g.stem, g.prints, book, axis_zero, stamp_anchor z i] with f s pr book zero r
  have y : Brief t c.u := (book.track (p := p) (i := i) (by
    rw [s] at f ⊢; exact .launch pr.1 f)).2.2
  refine ⟨y, ?_⟩
  have a := s.symm ▸ book.arrival pr i
  have r : Brief (stampTime z i) c.u := by rw [s]; exact r
  have w : c.pt (stampTime z i) = axis (stampTime z i) := a.hit.trans a.axis
  have eq (t) : inkPos station.wideZoom c.u c.z t = field (c.pt t) := rfl
  let v := field (c.pt t) 0
  rcases le_total (stampTime z i) t with b | b
  · have k := a.ink.secant _ _ r.within y.within b
    simp only [eq, w, zero, sub_zero] at k
    have u := mul_le_mul_of_nonneg_left (le_abs_self v) B_pos.le
    rw [abs_of_nonneg (sub_nonneg.mpr b)]
    exact ⟨k.2.trans u, k.1.trans u⟩
  · have k := a.ink.secant _ _ y.within r.within b
    simp only [eq, w, zero, zero_sub, Pi.neg_apply, X.tail_neg, norm_neg] at k
    have u := mul_le_mul_of_nonneg_left (neg_le_abs v) B_pos.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr b)]
    exact ⟨k.2.trans u, k.1.trans u⟩

theorem near_time (h : Cast.Here c t) (e : c.pt t =ₚ axis t) :
    t =ₚ stampTime z i := by
  have d := ((axis_iff _).mp e).proj 0
  have w := (g.secant h).mono fun k => k.2.2
  vdom [w, d]

end Print

theorem height (h : Cast.Here c t) : Height (c.pt t) c.u := by
  by_cases e : Ev c.Printing
  · obtain ⟨_, _, _, g⟩ := print_case e
    exact .inr ⟨(g.secant h).mono fun k => k.1, (g.secant h).mono fun k => k.2.1⟩
  · exact .inl ⟨_, level h (Ev.not_iff.mpr e)⟩

/-! ## Wiring and census -/

theorem at_knot (h : Cast.Here c t) (g : Ripe a) (e : c.pt t =ₚ a.pt) :
    Hop c.knot a c.z.2 (c.dir a.t) := by
  have w := g.level.near (Young.refl a.t).span (height h) e.symm
  exact (light h).hop_of_hit g (half_of_quarter w) e

theorem depth_law : DepthLaw where
  live_iff h := (live h).trans span_exp
  axis {c t} h np := by
    rw [live h]
    simpa only [UpTo, not_not] using! (level h np).awake.symm
  pose {c t} h := by
    have a := (light h.toHere).aim.shell
    have e : Ev (freq (c.pose t) = charge stationI c.knot.pt c.z.2 t) := by
      evt [(light h.toHere).launch] with k
      rw [charge, ← k]; rfl
    evrw [e]
    have span : Span K.g (c.knot.pt 0) t := lit_span h
    vdom [reg.charge_bound a span, reg.charge_lo a span]
  meet h g e := (height h.toHere).near (height g.toHere) (lit_span h) (lit_span g) e

theorem nearby (h : Cast.Live c t) (g : Cast.Live d s)
    (e : c.pt t =ₚ d.pt s) : Nearby c.u d.u :=
  half_of_quarter (depth_law.meet h g e)

theorem wiring : Wiring where
  knot := knot_spacing
  time := time_spacing
  link := link
  aligned {c b t s} h g e z age := by
    have f := light h.toHere
    have k := light g.toHere
    have n := nearby g h (UpTo.symm e)
    exact link_full (f.hop_of_align k n (lit_span h) e z) age (.of_eq f.launch) (.of_eq k.launch)

theorem probe_gate {x y : ℋ Addr}
    (h : Cast.Here (.probe x i) t) (g : Gate y)
    (e : (Cast.probe x i).pt t =ₚ gatePt y j) : Ev (x = y ∧ i = j) :=
  (Hop.gates (at_knot h (g.ripe j) e)).1

omit [Aero] in
theorem rule_np (l : ℋ Lens) : Ev (¬ (Cast.rule l).Printing) := by
  evt []; rintro ⟨_, _, g, _⟩; cases g

theorem census : Census where
  lens a b h := by
    refine ⟨gallery a b, gallery_few (by vdom [h]), ?_⟩
    evt [display] with d
    exact fun l => d.gallery_mem
  inner a b r h pos lo := by
    let z : ℋ ℝ := Real.log K.val
    have hz : z ≲ₚ 1 := Scale.Bd.zero_iff.mp K.log_mag.bd
    refine ⟨gallery (a - z) (b + z), gallery_few ?_, ?_⟩
    · vdom [h, hz]
    rw [Ev.forall_iff]; intro l; rw [Ev.imp_iff]; intro hl
    rw [Ev.forall_iff]; intro t
    rw [Ev.imp_iff]; intro m; rw [Ev.imp_iff]; intro fin; rw [Ev.imp_iff]; intro dist
    have awake : Span K.g l.t t := by
      apply ((Lit.light hl).level (rule_np l) fin).awake.mp
      change ¬ (Cast.rule l).pt t =ₚ station.orbit.ray t
      vdom [dist, lo, pos]
    evt [display, hl, m, span_log awake] with d hl m w
    apply d.gallery_mem hl
    change |t - l.t| ≤ z at w
    rw [abs_le] at w
    constructor <;> linarith only [w, m.1, m.2]

/-! ## Angular labels and dead samples -/

open Filter Topology

variable {l : ℋ Lens}

omit [Aero] in
theorem compact_time (h : Ev (Window t)) : t ≲ₒ 1 := by
  have b : Ev (|t| ≤ 2 * Δ) := h.mono fun g => abs_le.mpr g
  vdom [b]

theorem Light.window (h : Light c) (g : Light d) (e : Nearby c.u d.u) :
    ∃ j : ℋ ℤ, Ev (Window (c.shift j).u) ∧ Ev (Window (d.shift j).u) := by
  obtain ⟨j, a, b⟩ := e.window
  use j
  evrw [h.copy_time j, g.copy_time j]
  exact ⟨a, b⟩

omit [Aero] in
theorem Plain.shift (np : Plain c) (j : ℋ ℤ) : Plain (c.shift j) := by
  evt [np]; revert np
  cases c <;> simp [Cast.shift, Cast.Printing]

namespace Light
variable (h : Light c)
include h

theorem admits (np : Plain c) : Ev (design.Admits (event c.u c.z) c.z.2) := by
  evt [np, h.flight] with np f
  rw [f.launch]
  by_cases k : c.Rule
  · exact .inr (f.rule k)
  · exact .inl (f.guide k np)

theorem label (np : Plain c) : Band c.y := by
  evt [np, h.flight] with np f
  have r := f.run np
  refine ⟨r.label, (X.norm_tail_le _).trans ?_⟩
  apply le_of_tendsto ((continuous_fst.tendsto _ |>.comp (r.basin.tendsto c.u)).norm)
  filter_upwards [eventually_le_atBot c.finish] with t g
  exact (r.bounds t g).2.1

theorem base_limit (np : Plain c) (w : Ev (Window c.u)) :
    ∃ (u : ℝ) (z : Phase 3), Cv c.u u ∧ Cv c.z z ∧
      len z.1 < 1 ∧ flatStation.wideZoom.Basin u z := by
  have e : Ev (len c.z.1 ≤ 0.5) := by
    evt [h.flight, h.launch] with f l
    exact (f.knot.escape f.unit l).1.start.le
  have b : c.z.1 ≲ₒ 1 := by
    refine ⟨0.5, ?_⟩
    evt [e]
    rw [abs_one, mul_one]
    exact (norm_le_len _).trans e
  have q : c.z ≲ₒ 1 := prod_dom b h.aim.shell.bound
  obtain ⟨z, cz⟩ := q.exists_cv
  obtain ⟨u, cu⟩ := (compact_time w).exists_cv
  have cf := cz.post continuous_fst.continuousAt
  have cs := cz.post continuous_snd.continuousAt
  have ce : Cv (event c.u c.z) (event u z) :=
    (Cv.post (cu.prodMk_nhds cf) X.continuous_cons.continuousAt : _) -- infer before matching
  have d : design.Admits (event u z) z.2 :=
    (isClosed_closure.union isClosed_closure).mem_of_tendsto (ce.prodMk_nhds cs) (h.admits np)
  have unit : freq z = 1 := tendsto_nhds_unique (cs.post continuous_len.continuousAt)
    (tendsto_const_nhds.congr' (h.aim.mono fun g => g.symm))
  refine ⟨_, _, cu, cz, ?_, (Material.flat.wide.run u z unit d).basin⟩
  exact (le_of_tendsto (cf.post continuous_len.continuousAt) e).trans_lt (by norm_num)

theorem anchor (np : Plain c) :
    ∃ (i : ℋ ℤ), ∃ (u : ℝ) (z : Phase 3), Cv (c.u - mark i) u ∧
      Cv c.z z ∧ len z.1 < 1 ∧ flatStation.wideZoom.Basin u z := by
  obtain ⟨j, w, _⟩ := h.window h (Nearby.of .refl)
  obtain ⟨u, z, cu, cz, r, b⟩ := (h.shift j).base_limit (np.shift j) w
  refine ⟨-j, u, z, ?_, cz.congr' ((h.echo j).mono fun k => k.z), r, b⟩
  simpa using cu.congr' (h.copy_time j)

theorem fades (np : Plain c) (fin : Ev (t ≤ c.finish)) (d : ¬ Span K.g c.u t) :
    X.tail (c.sample t).1 =ₚ c.y := by
  obtain ⟨i, u, z, cu, cz, r, hb⟩ := h.anchor np
  have a : Cv (Zoom.offset (mark i) (c.u, c.u, c.z)) (u, u, z) :=
    cu.prodMk_nhds (cu.prodMk_nhds cz)
  have k : Ev (t - c.u ≤ Δ / 100) := (h.level np fin).upper
  have bot : StableAttractors.Follows (t - mark i) atBot := by
    simpa using (dive k d).atBot_add cu
  obtain ⟨b, p, g⟩ := (Aero.follows i).tail_dist a bot r hb
  have e := (price_fade k d p).smaller g.of_ordinary
  exact (upTo_iff.mpr e).fst.tail

end Light

/-- At a meeting with a live nonprinter the other cast is live too. -/
theorem everyone_live (h : Cast.Live c t) (np : Plain c)
    (g : Cast.Here d s) (e : c.pt t =ₚ d.pt s) : Cast.Live d s := by
  rw [live g]
  rcases height g with ⟨_, a⟩ | ⟨b, _⟩
  · refine a.awake.mp fun z => (level h.toHere np).awake.mpr (lit_span h) ?_
    exact e.trans (z.trans (axis_close (e.proj 0).symm))
  · exact b.span

variable {w : ℋ (X 4)}

theorem mimic (h : Mimic c t w) :
    (c.sample t).1 =ₚ dial pace (c.u - w 0) (X.tail w - Cyl.focus) := by
  simpa only [tail_uncom, depth_inv, dil_eq] using h.sample

theorem mimic_field (h : Mimic c t w) (np : Plain c) :
    field (c.pt t) =ₚ X.tail w - Cyl.focus := by
  have g := level h.toHere np
  evrw [g.pos]
  have e := retick (t := c.pt t 0) g.band (mimic h) (UpTo.symm h.time)
  have k := (rapid_pace.cap g.upper).close e
  simpa only [dial_dial, sub_add_sub_cancel, sub_self, dial_zero] using k

theorem mimic_meet (h : Mimic c t w) (g : Mimic d s w) (np : Plain c) (np' : Plain d) :
    c.pt t =ₚ d.pt s :=
  of_field (UpTo.trans h.time (UpTo.symm g.time))
    ((mimic_field h np).trans (mimic_field g np').symm)

theorem mimic_y (h : Mimic c t w) (g : Mimic d s w)
    (np : Plain c) (np' : Plain d) (dead : ¬ Cast.Live c t) :
    c.y =ₚ dial slow (c.u - d.u) d.y := by
  -- Band comparison gives ages and the ratio of angular samples.
  have k := rapid_pace.ages (mimic h) (mimic g) (level h.toHere np).band (level g.toHere np').band
  have cap := k.mono fun a => (le_abs_self _).trans a.le
  have r := (rapid_pace.ratio (mimic h) (mimic g) cap).tail
  simp only [tail_dial] at r
  have dead' : ¬ Cast.Live d s :=
    fun z => dead (everyone_live z np' h.toHere (mimic_meet g h np' np))
  rw [live h.toHere] at dead
  rw [live g.toHere] at dead'
  have x := (light h.toHere).fades np (finish h.toHere) dead
  have y := (light g.toHere).fades np' (finish g.toHere) dead'
  exact x.symm.trans (r.trans ((rapid_slow.cap cap).close y))

/-! For ruling clearance -/

theorem ruler_angle (h : Cast.Live (.rule l) t) (g : Cast.Live c s)
    (e : (Cast.rule l).pt t =ₚ c.pt s)
    (a : (Cast.rule l).dir t =ₚ c.dir s) : Ev (c = .rule l) :=
  Hop.rule_cast ((light h.toHere).hop_of_align (light g.toHere)
    (nearby h g e).symm (lit_span h) e a) (light g.toHere)

theorem live_shift (h : Cast.Live c t) (j : ℋ ℤ) :
    Cast.Live (c.shift j) (t + mark j) := by
  have a := light h.toHere
  have g : Cast.Here (c.shift j) (t + mark j) := ⟨a.shift j, by
    evt [a.echo j, h.has] with e k; exact (e.has t).mpr k⟩
  rw [live g]
  evrw [a.copy_time j]
  simpa only [Span, add_sub_add_right_eq_sub] using lit_span h

omit [Epoch] [Aero] in
theorem shift_inj (j : ℤ) : Function.Injective (fun l : Lens => l.shift j) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩
  simp [Lens.shift]

omit [Epoch] [Aero] in
theorem shift_ne (n : Ev (c ≠ .rule l)) (j : ℋ ℤ) :
    Ev (c.shift j ≠ .rule (l.shift j)) := by
  evt [n]
  revert n; cases c <;> simp [Cast.shift, (shift_inj j).eq_iff]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop
