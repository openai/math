module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Chart
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv

-- end internal

/-!
# The punctured-space coordinate map of V B1

`pun` gives the global chart by an interpolation of the two clocks.
This file records coordinate/diffeomorphism facts and metric consequences.

* Diffeomorphisms onto images from the larger cylinder domains (`chart`).
  Compatibility (`pun_cross`, `pun_echo`); tube images cover (`pun_cover`).
* `toPair` sends a metric in the global chart to rescaled metrics in the two
  cylinders; `toPair_periodic` for DSS metrics.
* Given `Good` cylinder metrics so obtained, the global time is temporal
  (`pun_isTime`; `temporal_of_good` for the metric in the global chart).
  For rays, see `ChartRay`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

noncomputable section

open Extensions
open scoped Price
open Cyl

@[expose] public section

/- Off axis, on either cylinder, use polar data:
`τ` (inner time), `r` increasing towards cap, spatial direction.
On the section `τ = 0`, blend weights `pa, pb` (latter includes outer scaling)
give time `pt` and radius `pr` for the global coordinates. At other times
multiply through by `exp (-τ)`. Hence the angle `ratio` is a shareable
variable to connect cylinder data `r` and global data `time / radius`. -/

def pa (r : ℝ) := 1 - step r
def pb (r : ℝ) := step r * Real.exp r

def pr (r : ℝ) := pa r * r + pb r * (1.5 - r)
def pt (r : ℝ) := pb r - pa r

/-- The angle `time / radius` in the global coordinates as a function of `r`. -/
def ratio (r : ℝ) := pt r / pr r

end

open Real Set _root_.Filter Topology

/-! ### The angle `time / radius` -/

section
variable {r : ℝ}

-- begin internal

theorem step_zero (h : r ≤ 0.6) : step r = 0 :=
  smoothTransition.zero_of_nonpos (by price)

theorem step_one (h : 0.9 ≤ r) : step r = 1 :=
  smoothTransition.one_of_one_le (by price)

theorem step_nonneg (r : ℝ) : 0 ≤ step r := smoothTransition.nonneg _

theorem pa_nonneg (r : ℝ) : 0 ≤ pa r := sub_nonneg.mpr (smoothTransition.le_one _)

theorem pb_nonneg (r : ℝ) : 0 ≤ pb r := mul_nonneg (step_nonneg r) (exp_pos _).le

theorem pa_pb (r : ℝ) : 0 < pa r ∨ 0 < pb r := by
  rcases (step_nonneg r).eq_or_lt with h | h
  · left; rw [pa, ← h, sub_zero]; exact zero_lt_one
  · exact .inr (mul_pos h (exp_pos _))

-- end internal

public theorem pr_pos {r : ℝ} (h : 0 < r) (h' : r < 1.5) : 0 < pr r := /-impl-/
  (pa_pb r).elim
    (fun ha => add_pos_of_pos_of_nonneg (mul_pos ha h)
      (mul_nonneg (pb_nonneg r) (sub_pos.mpr h').le))
    (fun hb => add_pos_of_nonneg_of_pos (mul_nonneg (pa_nonneg r) h.le)
      (mul_pos hb (sub_pos.mpr h')))

-- begin internal

theorem step_deriv_nonneg (r : ℝ) : 0 ≤ deriv step r :=
  (show Monotone step from fun _ _ h => smoothTransition.monotone (by price)).deriv_nonneg

theorem step_cAt (k : ℕ∞) (r : ℝ) : CAt k step r :=
  smoothTransition.contDiff.contDiffAt.comp _
    ((contDiffAt_id.sub contDiffAt_const).div_const _)

theorem pa_cAt (k : ℕ∞) (r : ℝ) : CAt k pa r := contDiffAt_const.sub (step_cAt k r)
theorem pb_cAt (k : ℕ∞) (r : ℝ) : CAt k pb r := (step_cAt k r).mul contDiffAt_id.exp

-- end internal

public theorem pr_cAt (k : ℕ∞) (r : ℝ) : CAt k pr r := /-impl-/
  ((pa_cAt k r).mul contDiffAt_id).add
    ((pb_cAt k r).mul (contDiffAt_const.sub contDiffAt_id))

public theorem pt_cAt (k : ℕ∞) (r : ℝ) : CAt k pt r := /-impl-/ (pb_cAt k r).sub (pa_cAt k r)

public theorem ratio_cAt (k : ℕ∞) (h : r ∈ Ioo (0 : ℝ) 1.5) : CAt k ratio r := /-impl-/
  (pt_cAt k r).div (pr_cAt k r) (pr_pos h.1 h.2).ne'

/-- Off axis, angle increases through the transition. -/
public theorem ratio_deriv_pos {r : ℝ} (h : 0 < r) (h' : r < 1.5) : 0 < deriv ratio r := /-impl-/ by
  have da : HasDerivAt pa (-deriv step r) r := (step_cAt 1 r).diff1.hasDerivAt.const_sub _
  have db : HasDerivAt pb (deriv step r * exp r + pb r) r :=
    (step_cAt 1 r).diff1.hasDerivAt.mul (hasDerivAt_exp _)
  have dr := (da.mul (hasDerivAt_id' r)).add
    (db.mul ((hasDerivAt_id' r).const_sub 1.5))
  refine lt_of_lt_of_eq ?_ ((db.sub da).div dr (pr_pos h h').ne').deriv.symm
  refine div_pos ?_ (sq_pos_of_pos (pr_pos h h'))
  suffices z : 0 < (pa r - pb r) ^ 2 / 4 + 0.75 * ((pa r) ^ 2 + (pb r) ^ 2)
      + 1.5 * (deriv step r * exp r) by
    refine z.trans_eq ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    unfold pa pb
    ring
  have hp := step_deriv_nonneg r
  rcases pa_pb r with h | h <;> positivity

public theorem strict_ratio : StrictMonoOn ratio (Ioo (0 : ℝ) 1.5) := /-impl-/ by
  refine strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ h => (ratio_cAt 1 h).continuousAt.continuousWithinAt) ?_
  intro x hx
  exact ratio_deriv_pos (interior_subset hx).1 (interior_subset hx).2

public theorem polarLow (h : r ≤ 0.6) : pt r = -1 ∧ pr r = r := /-impl-/ by
  simp [pt, pr, pb, pa, step_zero h]

public theorem polarUp (h : 0.9 ≤ r) : pt r = exp r ∧ pr r = exp r * (1.5 - r) := /-impl-/ by
  simp [pt, pr, pb, pa, step_one h]

public theorem ratio_upper {r : ℝ} (h : 0.9 ≤ r) : ratio r = (1.5 - r)⁻¹ := /-impl-/ by
  rw [ratio, (polarUp h).1, (polarUp h).2, div_eq_mul_inv, mul_inv,
    mul_inv_cancel_left₀ (exp_pos r).ne']

-- begin internal

theorem ratio_onto (a : ℝ) : ∃ r ∈ Ioo (0 : ℝ) 1.5, ratio r = a := by
  let f := fun r => pt r - a * pr r
  have hf : ContinuousOn f (Icc 0 1.5) := fun r _ =>
    ((pt_cAt 1 r).continuousAt.sub
     (continuousAt_const.mul (pr_cAt 1 r).continuousAt)).continuousWithinAt
  have hv : 0 ∈ Ioo (f 0) (f 1.5) := by
    unfold f
    rw [(polarLow (by norm_num)).1, (polarLow (by norm_num)).2,
        (polarUp (by norm_num)).1, (polarUp (by norm_num)).2]
    simpa using exp_pos (1.5 : ℝ)
  obtain ⟨r, hr, e⟩ := intermediate_value_Ioo (by norm_num) hf hv
  exact ⟨r, hr, (div_eq_iff (pr_pos hr.1 hr.2).ne').mpr (sub_eq_zero.mp e)⟩

-- end internal

end

/-! ### Polar description -/

variable {x : X 4} {s : Side}

/-- Inner time: extended to the outer chart by `τ+t=r`. -/
@[expose] public def punTau : Side → X 4 → ℝ
  | .inner, x => x 0
  | .outer, x => r .outer x - x 0

public theorem pun_polar_all (s : Side) (x : X 4) : pun s x =
    exp (-punTau s x) • X.cons (pt (r s x))
      ((pr (r s x) / rad x) • X.tail x) := /-impl-/ by
  rw [← X.cons_smul, smul_smul]
  have p : pun s x =
      let a := (1 - step (r s x)) * exp (-punTau s x)
      let b := step (r s x) * exp (r s x - punTau s x)
      X.cons (b - a) (((a * r s x + b * (1.5 - r s x)) / rad x) • X.tail x) := by cases s <;> rfl
  rw [p]; dsimp only
  rw [sub_eq_add_neg (r s x) (punTau s x), exp_add]
  refine congrArg₂ X.cons ?_ (congrArg (· • X.tail x) ?_)
  · unfold pt pb pa; ring
  · unfold pr pa pb; ring

public theorem pun_polar (x : X 4) :
    pun .inner x = Real.exp (-x 0) •
      X.cons (pt (rad x)) ((pr (rad x) / rad x) • X.tail x) := /-impl-/ pun_polar_all .inner x

-- begin internal

theorem tail_eq_zero (hx : rad x = 0) : X.tail x = 0 :=
  not_ne_iff.mp (fun h => (rad_pos.mpr h).ne' hx)

theorem radial_cancel (c : ℝ) :
    ((c * rad x) / rad x) • X.tail x = c • X.tail x := by
  by_cases h : rad x = 0
  · simp only [tail_eq_zero h, smul_zero]
  · rw [mul_div_cancel_right₀ _ h]

-- end internal

public theorem pun_inner {x : X 4} (hx : rad x ≤ 0.6) :
    pun .inner x = Real.exp (-x 0) • X.cons (-1) (X.tail x) := /-impl-/ by
  rw [pun_polar, (polarLow hx).1, (polarLow hx).2]
  simp only [show (rad x / rad x) • X.tail x = X.tail x by
    simpa only [one_mul, one_smul] using radial_cancel (x := x) 1]

public theorem pun_outer {x : X 4} (hx : rad x ≤ 0.6) :
    pun .outer x = Real.exp (x 0) • X.cons 1 (X.tail x) := /-impl-/ by
  have h : 0.9 ≤ r .outer x := by rw [r]; price
  rw [pun_polar_all, (polarUp h).1, (polarUp h).2, r, sub_sub_cancel,
    radial_cancel, show X.cons (exp (1.5 - rad x)) ((exp (1.5 - rad x)) • X.tail x) =
      exp (1.5 - rad x) • X.cons 1 (X.tail x) by rw [← X.cons_smul, mul_one],
    smul_smul, ← exp_add, punTau, r, neg_sub, sub_add_cancel]

-- begin internal

theorem center (s : Side) (hx : rad x ≤ 0.6) :
    pun s x = exp (s.sign * x 0) • X.cons s.sign (X.tail x) := by
  cases s
  · rw [pun_inner hx, Side.sign, neg_mul, one_mul]
  · rw [pun_outer hx, Side.sign, one_mul]

-- end internal

/-- Compatibility: cylinder-based coordinates for the same event give the same point. -/
public theorem pun_cross (s : Side) {x : X 4} (hx : x ∈ chart) (h : 0 < rad x) :
    pun s.other (cross s x) = pun s x := /-impl-/ by
  have d : rad x ∈ Ioo (0 : ℝ) 1.5 := ⟨h, hx⟩
  have e : punTau s.other (cross s x) = punTau s x := by
    cases s
    · change r (Side.inner.other) _ - _ = x 0
      rw [r_cross d, cross_time, sub_sub_cancel]
    · rfl
  rw [pun_polar_all, pun_polar_all, e, r_cross d]
  have a : (rad (cross s x))⁻¹ • X.tail (cross s x) = (rad x)⁻¹ • X.tail x := ang_cross d
  simp only [div_eq_mul_inv, ← smul_smul, a]

public theorem pun_echo (s : Side) (L : ℝ) (x : X 4) :
    pun s (echo s L x) = Real.exp (-L) • pun s x := /-impl-/ by
  have e : r s (echo s L x) = r s x := by cases s <;> simp only [r, rad_echo]
  have t : -punTau s (echo s L x) = -L + -punTau s x := by
    cases s
    · rw [punTau, punTau, echo_time, Side.sign]; ring
    · rw [punTau, punTau, echo_time, e, Side.sign]; ring
  rw [pun_polar_all, pun_polar_all, e, t, rad_echo, echo_tail, exp_add, smul_smul]

-- begin internal

theorem near_center (h : rad x < 0.6) : ∀ᶠ y in 𝓝 x, rad y ≤ 0.6 :=
  (continuous_rad.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h => le_of_lt h

theorem central (h : rad x = 0) : rad x < 0.6 := by price

-- end internal

public theorem pun_cAt (s : Side) (k : ℕ∞) (x : X 4) : CAt k (pun s) x := /-impl-/ by
  have h0 : CAt k (fun x : X 4 => x 0) x := contDiffAt_apply ..
  rcases (rad_nonneg x).eq_or_lt with h | h
  · have c : CAt k (fun _ => s.sign) x := contDiffAt_const
    refine ((c.mul h0).exp.smul (c.xcons X.contDiff_tail.contDiffAt)).congr_of_eventuallyEq ?_
    exact (near_center (central h.symm)).mono fun _ h => center s h
  · have hr := r_cAt (k := k) (s := s) h
    have ht : CAt k (punTau s) x := by
      cases s
      · exact h0
      · exact hr.sub h0
    rw [show pun s = _ from funext (pun_polar_all s)]
    have ha := (pt_cAt k _).comp _ hr
    have hb := ((pr_cAt k _).comp _ hr).div (rad_cAt h) h.ne'
    exact ht.neg.exp.smul (ha.xcons (hb.smul X.contDiff_tail.contDiffAt))

public theorem jac_pun_echo (s : Side) (L : ℝ) (x : X 4) :
    jac (pun s) (echo s L x) = Real.exp (-L) • jac (pun s) x := /-impl-/ by
  have e : (fun y => pun s (y + X.cons (-s.sign * L) 0)) = exp (-L) • pun s := by
    simp only [← echo_eq, pun_echo]
    rfl
  refine Mat.ext_mv fun v => ?_
  rw [jac_mv, Mat.smul_mv, jac_mv, echo_eq, ← fderiv_comp_add_right, e,
    fderiv_const_smul (pun_cAt s 1 _).diff1]
  rfl

public theorem tube_subset_chart : tube 1 ⊆ chart := /-impl-/
  fun _ h => lt_of_le_of_lt (tube_mem.mp h) (by norm_num)

public theorem isOpen_chart : IsOpen chart := /-impl-/ isOpen_lt continuous_rad continuous_const

/-! ### Away from the axis -/

-- begin internal

abbrev Ann (x : X 4) := rad x ∈ Ioo (0 : ℝ) 1.5

theorem Ann.r_mem (hx : Ann x) (s : Side) : r s x ∈ Ioo (0 : ℝ) 1.5 := by
  cases s
  · exact hx
  · exact ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

theorem time_polar (s : Side) (x : X 4) :
    pun s x 0 = exp (-punTau s x) * pt (r s x) := by rw [pun_polar_all]; rfl

theorem Ann.p_pos (hx : Ann x) (s : Side) : 0 < pr (r s x) :=
  pr_pos (hx.r_mem s).1 (hx.r_mem s).2

theorem Ann.rad_eq (hx : Ann x) (s : Side) :
    rad (pun s x) = exp (-punTau s x) * pr (r s x) := by
  rw [pun_polar_all, ← X.cons_smul, rad_cons, len_smul, abs_of_pos (exp_pos _), len_smul,
    abs_of_pos (div_pos (hx.p_pos s) hx.1)]
  rw [show len (X.tail x) = rad x by rfl, div_mul_cancel₀ _ hx.1.ne']

theorem Ann.rad_p (hx : Ann x) (s : Side) : 0 < rad (pun s x) := by
  rw [hx.rad_eq s]
  exact mul_pos (exp_pos _) (hx.p_pos s)

def sight (y : X 4) := y 0 / rad y

theorem Ann.sight_eq (hx : Ann x) (s : Side) :
    sight (pun s x) = ratio (r s x) := by
  rw [sight, ratio, time_polar, hx.rad_eq s, mul_div_mul_left _ _ (exp_pos _).ne']

theorem tail_polar (hx : Ann x) (s : Side) :
    X.tail (pun s x) = (rad (pun s x) / rad x) • X.tail x := by
  rw [hx.rad_eq, pun_polar_all, ← X.cons_smul, X.tail_cons, smul_smul, mul_div_assoc]

-- end internal

/-- Even outside its cylinder, `pun` maps to punctured space. -/
public theorem pun_ne_zero (s : Side) (x : X 4) : pun s x ≠ 0 := /-impl-/ by
  intro e
  have z : pun s x 0 = 0 := by rw [e]; rfl
  rw [time_polar] at z
  have z := (mul_eq_zero.mp z).resolve_left (exp_pos _).ne'
  have ha : 0.6 < r s x := by
    by_contra! h
    rw [(polarLow h).1] at z
    norm_num at z
  have hb : r s x < 0.9 := by
    by_contra! h
    rw [(polarUp h).1] at z
    exact (exp_pos _).ne' z
  have hx : Ann x := by
    cases s <;> rw [r] at ha hb <;> constructor <;> price
  exact (rad_pos.mp (hx.rad_p s)) (by rw [e]; rfl)

/-! ### Reconstruction

Given `r` from the angle, recover time from the size of the spatial
part in the punctured chart; directions agree. Read back into inner; transition for outer.
-/

-- begin internal

def recover (R : ℝ) (y : X 4) : X 4 :=
  X.cons (-log (rad y / pr R)) ((R / rad y) • X.tail y)

theorem recover_rad {R : ℝ} (hr : 0 < R) (d : 0 < rad x) : rad (recover R x) = R := by
  rw [recover, rad_cons, len_smul, abs_of_pos (div_pos hr d)]
  exact div_mul_cancel₀ _ d.ne'

def readBack : Side → ℝ → X 4 → X 4
  | .inner, R, y => recover R y
  | .outer, R, y => cross .inner (recover R y)

theorem Ann.recovers_inner (hx : Ann x) :
    recover (r .inner x) (pun .inner x) = x := by
  refine X.ext_tail ?_ ?_
  · rw [recover, X.cons_zero, hx.rad_eq, mul_div_cancel_right₀ _ (hx.p_pos _).ne',
      log_exp, neg_neg, punTau]
  · rw [recover, X.tail_cons, tail_polar hx, r, smul_smul, ← inv_div (rad (pun _ x)),
      inv_mul_cancel₀ (div_pos (hx.rad_p _) hx.1).ne', one_smul]

theorem Ann.recovers (hx : Ann x) (s : Side) :
    readBack s (r s x) (pun s x) = x := by
  cases s
  · exact hx.recovers_inner
  · -- The inner helper applies at the same event in inner coordinates.
    have e : r .inner (cross .outer x) = r .outer x := r_cross (s := .outer) hx
    have h : Ann (cross .outer x) := by
      change r .inner _ ∈ _
      rw [e]; exact hx.r_mem .outer
    have f : pun .inner (cross .outer x) = pun .outer x := pun_cross .outer hx.2 hx.1
    rw [readBack, ← e, ← f, h.recovers_inner]
    exact cross_cross (s := .outer) hx

theorem realize (s : Side) {R : ℝ} (h : R ∈ Ioo (0 : ℝ) 1.5)
    {y : X 4} (hy : 0 < rad y) (e : ratio R = sight y) :
    ∃ x, r s x = R ∧ pun s x = y := by
  let x := recover R y
  have d : rad x = R := recover_rad h.1 hy
  have hx : Ann x := by rw [Ann, d]; exact h
  have ex : exp (-x 0) = rad y / pr R := by
    rw [show x 0 = -log (rad y / pr R) from rfl, neg_neg,
      exp_log (div_pos hy (pr_pos h.1 h.2))]
  have z : pun .inner x = y := by
    rw [pun_polar, d, ← X.cons_smul, ex]
    refine X.ext_tail ?_ ?_
    · rw [X.cons_zero, div_mul_eq_mul_div, mul_div_assoc, ← ratio, e, sight,
        mul_div_cancel₀ _ hy.ne']
    · rw [X.tail_cons, show X.tail x = _ from X.tail_cons .., smul_smul, smul_smul,
        div_mul_div_cancel₀ (pr_pos h.1 h.2).ne', div_mul_div_cancel₀ h.1.ne',
        div_self hy.ne', one_smul]
  cases s
  · exact ⟨x, d, z⟩
  · exact ⟨cross .inner x, (r_cross (s := .inner) hx).trans d,
      (pun_cross .inner hx.2 hx.1).trans z⟩

-- end internal

/-! ### Axis inverse -/

-- begin internal

theorem unit_sign (s : Side) : s.sign * s.sign = 1 := by
  cases s <;> norm_num [Side.sign]

def level (s : Side) (y : X 4) := s.sign * y 0

def axisBack (s : Side) (y : X 4) : X 4 :=
  X.cons (s.sign * log (level s y)) ((level s y)⁻¹ • X.tail y)

theorem level_pun (s : Side) (h : rad x ≤ 0.6) :
    level s (pun s x) = exp (s.sign * x 0) := by
  rw [center s h, ← X.cons_smul, level, X.cons_zero, mul_comm (exp _) s.sign,
    ← mul_assoc, unit_sign, one_mul]

theorem axis_recovers (s : Side) (h : rad x ≤ 0.6) : axisBack s (pun s x) = x := by
  rw [axisBack, level_pun s h, center s h, ← X.cons_smul, X.tail_cons, smul_smul,
    inv_mul_cancel₀ (exp_pos _).ne', one_smul, log_exp, ← mul_assoc, unit_sign, one_mul]
  exact X.ext_tail rfl rfl

theorem axis_iff {s : Side} (hx : x ∈ chart) :
    rad (pun s x) = 0 ↔ rad x = 0 := by
  constructor
  · intro h
    by_contra e
    exact (Ann.rad_p (x := x) ⟨(rad_nonneg x).lt_of_ne (Ne.symm e), hx⟩ s).ne' h
  · intro h
    rw [center s (central h).le, ← X.cons_smul, rad_cons, len_smul]
    exact mul_eq_zero_of_right _ h

theorem axis_realize (s : Side) {y : X 4} (hy : y ≠ 0) (h : rad y = 0)
    (ht : 0 ≤ level s y) : ∃ x, rad x = 0 ∧ pun s x = y := by
  have e : level s y * s.sign = y 0 := by
    rw [level, mul_comm, ← mul_assoc, unit_sign, one_mul]
  have p : 0 < level s y := lt_of_le_of_ne ht fun z =>
    hy (X.ext_tail (by rw [← e, ← z, zero_mul]; rfl) (tail_eq_zero h))
  refine ⟨X.cons (s.sign * log (level s y)) 0, ?_, ?_⟩
  · rw [rad_cons, len_zero]
  rw [center s (by rw [rad_cons, len_zero]; norm_num), X.cons_zero, X.tail_cons,
    ← mul_assoc, unit_sign, one_mul, exp_log p, ← X.cons_smul, e, smul_zero]
  exact X.ext_tail rfl (tail_eq_zero h).symm

-- end internal

/-! ### Image

Away from axis the inner tube is exactly a sublevel of the angle.
-/

/-- Characterize image in punctured space of the inner closed tube of radius `R`. -/
public theorem pun_inner_image {y : X 4} (hy : y ≠ 0)
    {R : ℝ} (hr : R ∈ Set.Ioo (0 : ℝ) 1.5) :
    y ∈ pun .inner '' tube R ↔ y 0 ≤ ratio R * rad y := /-impl-/ by
  rcases (rad_nonneg y).eq_or_lt with h | h
  · rw [← h, mul_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have d : x ∈ chart := lt_of_le_of_lt (tube_mem.mp hx) hr.2
      have g := (axis_iff d).mp h.symm
      rw [pun_inner (central g).le, ← X.cons_smul, X.cons_zero, mul_neg_one]
      exact neg_nonpos.mpr (exp_pos _).le
    · intro ht
      obtain ⟨x, d, e⟩ := axis_realize .inner hy h.symm
        (by rw [level, Side.sign, neg_one_mul, neg_nonneg]; exact ht)
      exact ⟨x, d.trans_le hr.1.le, e⟩
  · rw [← div_le_iff₀ h]
    change _ ↔ sight y ≤ ratio R
    constructor
    · rintro ⟨x, hx, rfl⟩
      have d := tube_mem.mp hx
      have a : Ann x := by
        refine ⟨(rad_nonneg x).lt_of_ne (fun z => h.ne' ?_), d.trans_lt hr.2⟩
        exact (axis_iff (d.trans_lt hr.2)).mpr z.symm
      rw [a.sight_eq, r]
      exact strict_ratio.monotoneOn a hr d
    · intro ht
      obtain ⟨t, hd, e⟩ := ratio_onto (sight y)
      have d := (strict_ratio.le_iff_le hd hr).mp (e.trans_le ht)
      obtain ⟨x, hx, z⟩ := realize .inner hd h e
      exact ⟨x, hx.trans_le d, z⟩

public theorem pun_range_inner {y : X 4} (hy : y ≠ 0) (h : y 0 ≤ 0) :
    y ∈ pun .inner '' tube 1 := /-impl-/ by
  rw [pun_inner_image hy (by constructor <;> norm_num), ratio_upper (by norm_num)]
  exact h.trans (mul_nonneg (by norm_num) (rad_nonneg y))

public theorem pun_range_outer {y : X 4} (hy : y ≠ 0) (h : 0 ≤ y 0) :
    y ∈ pun .outer '' tube 1 := /-impl-/ by
  rcases (rad_nonneg y).eq_or_lt with d | d
  · obtain ⟨x, dx, e⟩ := axis_realize .outer hy d.symm
      (by rw [level, Side.sign, one_mul]; exact h)
    exact ⟨x, dx.trans_le zero_le_one, e⟩
  obtain ⟨t, hd, e⟩ := ratio_onto (sight y)
  have ht : 0.5 ≤ t := by
    refine (strict_ratio.le_iff_le (by constructor <;> norm_num) hd).mp ?_
    rw [e, ratio, (polarLow (by norm_num)).1, (polarLow (by norm_num)).2]
    exact le_trans (by norm_num) (div_nonneg h d.le)
  obtain ⟨x, hx, z⟩ := realize .outer hd d e
  rw [r] at hx
  exact ⟨x, tube_mem.mpr (by price only [hx, ht]), z⟩

/-- The two tubes cover the punctured space. See also `pun_range_inner`, `pun_range_outer`. -/
public theorem pun_cover {y : X 4} (hy : y ≠ 0) :
    ∃ s : Side, ∃ x ∈ tube 1, pun s x = y := /-impl-/ by
  rcases le_total (y 0) 0 with h | h
  · exact ⟨.inner, pun_range_inner hy h⟩
  · exact ⟨.outer, pun_range_outer hy h⟩

/-! ### Diffeomorphism

The reconstructions give global injectivity and also smooth local retractions.
This implies nonsingularity; hence smoothness of the global inverse.
-/

-- begin internal

theorem inject (s : Side) : InjOn (pun s) chart := by
  intro x hx y hy e
  have z : rad x = 0 ↔ rad y = 0 := by rw [← axis_iff (s := s) hx, e, axis_iff hy]
  by_cases h : rad x = 0
  · have k := z.mp h
    exact (axis_recovers s (central h).le).symm.trans
      ((congrArg (axisBack s) e).trans (axis_recovers s (central k).le))
  have a : Ann x := ⟨(rad_nonneg x).lt_of_ne (Ne.symm h), hx⟩
  have b : Ann y := ⟨(rad_nonneg y).lt_of_ne (Ne.symm (mt z.mpr h)), hy⟩
  have er : r s x = r s y := by
    apply strict_ratio.injOn (a.r_mem s) (b.r_mem s)
    rw [← a.sight_eq, e, b.sight_eq]
  calc
    x = _ := (a.recovers s).symm
    _ = y := by rw [er, e, b.recovers]

-- end internal

public theorem unpun_pun (s : Side) {x : X 4} (hx : x ∈ chart) :
    unpun s (pun s x) = x := /-impl-/ (inject s).leftInvOn_invFunOn hx

-- begin internal

theorem smoothBack {R : X 4 → ℝ} (c : CAt ⊤ R x)
    (hr : R x ∈ Ioo (0 : ℝ) 1.5) (d : 0 < rad x) (s : Side) :
    CAt ⊤ (fun y => readBack s (R y) y) x := by
  have p := pr_pos hr.1 hr.2
  have a : CAt ⊤ (fun y => log (rad y / pr (R y))) x :=
    ((rad_cAt d).div ((pr_cAt ⊤ _).comp x c) p.ne').log (div_pos d p).ne'
  have b : CAt ⊤ (fun y => recover (R y) y) x :=
    a.neg.xcons ((c.div (rad_cAt d) d.ne').smul X.contDiff_tail.contDiffAt)
  cases s
  · exact b
  · exact (cross_cAt (by rw [recover_rad hr.1 d]; exact hr.1)).chain b

theorem retraction (s : Side) (hx : x ∈ chart) :
    ∃ B : X 4 → X 4, CAt ⊤ B (pun s x) ∧ ∀ᶠ z in 𝓝 x, B (pun s z) = z := by
  rcases (rad_nonneg x).eq_or_lt with h | h
  · have p : level s (pun s x) ≠ 0 := by
      rw [level_pun s (central h.symm).le]; exact (exp_pos _).ne'
    have c : CAt ⊤ (level s) (pun s x) := contDiffAt_const.mul (contDiffAt_apply ..)
    exact ⟨axisBack s,
      (contDiffAt_const.mul (c.log p)).xcons ((c.inv p).smul X.contDiff_tail.contDiffAt),
      (near_center (central h.symm)).mono fun _ => axis_recovers s⟩
  have a : Ann x := ⟨h, hx⟩
  have r₀ := a.r_mem s
  have inj : Function.Injective (fderiv ℝ ratio (r s x)) := by
    intro u v e
    rw [fderiv_eq_deriv_mul, fderiv_eq_deriv_mul] at e
    exact mul_left_cancel₀ (ratio_deriv_pos r₀.1 r₀.2).ne' e
  obtain ⟨f, cf, ef, -⟩ := (ratio_cAt ⊤ r₀).exists_inverse le_top inj
  refine ⟨fun y => readBack s (f (sight y)) y, ?_, ?_⟩
  · have d := a.rad_p s
    have cs : CAt ⊤ sight (pun s x) := (contDiffAt_apply ..).div (rad_cAt d) d.ne'
    rw [← a.sight_eq] at cf
    refine smoothBack (cf.comp _ cs) ?_ d s
    rw [Function.comp_apply, a.sight_eq, ef.self_of_nhds]
    exact r₀
  · have ea : ∀ᶠ z in 𝓝 x, Ann z :=
      continuous_rad.continuousAt.eventually (isOpen_Ioo.mem_nhds a)
    filter_upwards [ea, (r_cAt (s := s) (k := 1) h).continuousAt.eventually ef]
      with z az ez
    rw [az.sight_eq, ez, az.recovers]

-- end internal

public theorem pun_det (s : Side) {x : X 4} (hx : x ∈ chart) :
    (jac (pun s) x).det ≠ 0 := /-impl-/ by
  obtain ⟨B, c, e⟩ := retraction s hx
  apply Mat.det_ne_of_left_inv (B := jac B (pun s x))
  rw [← jac_comp (c.differentiableAt (by decide)) (pun_cAt s 1 x).diff1, ← jac_id x]
  exact jac_congr e

-- begin internal

lemma injective_dpun (s : Side) (hx : x ∈ chart) :
    Function.Injective (fderiv ℝ (pun s) x) :=
  jac_det_ne_iff.mp (pun_det s hx)

theorem nhds_pun (s : Side) (hx : x ∈ chart) :
    𝓝 (pun s x) = map (pun s) (𝓝 x) :=
  ((pun_cAt s ⊤ x).inverse_facts le_top (injective_dpun s hx)).1.symm

-- end internal

public theorem unpun_cAt (s : Side) (k : ℕ∞) {x : X 4} (hx : x ∈ chart) :
    CAt k (unpun s) (pun s x) := /-impl-/ by
  have g := (pun_cAt s ⊤ x).inverse_facts le_top (injective_dpun s hx)
  have left := eventually_of_mem (isOpen_chart.mem_nhds hx) fun _ hz => unpun_pun s hz
  exact (g.2.1 _ left).lower le_top

public theorem pun_image_open (s : Side) : IsOpen (pun s '' chart) := /-impl-/
  (inverse_on isOpen_chart (fun x _ => pun_cAt s ⊤ x) le_top
    (fun _ => injective_dpun s)).1

/-! ### Metric correspondence -/

variable {g : GField} {k : ℕ∞}

public theorem phys_toPair (g : GField) (s : Side) :
    phys ell (toPair g) s = pullMetric (pun s) g := /-impl-/ by
  funext x
  rw [phys, toPair, smul_smul, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_smul]

public theorem toPair_cAt (s : Side) (x : X 4) (h : CAt k g (pun s x)) :
    CAt k (toPair g s) x := /-impl-/
  ((contDiffAt_const.mul (ell_cAt s x)).exp).smul
    ((h.chain (pun_cAt s k x)).pull (jac_reg (pun_cAt s _ x)))

-- begin internal

theorem pull_scale (a : ℝ) (g A : Mat 4) :
    g.pull (a • A) = a • a • g.pull A := by
  simp only [Mat.pull, Mat.tp_smul, Mat.smul_mm, Mat.mm_smul]

-- end internal

/-- Periodicity `dilation` to periodicity `time translation`. -/
public theorem toPair_periodic (s : Side) {L : ℝ} (h : ∀ x, g (Real.exp L • x) = g x) :
    Periodic (toPair g s) L := /-impl-/ by
  have he (x : X 4) : toPair g s (echo s (-L) x) = toPair g s x := by
    unfold toPair pullMetric
    rw [(ell_good 1 (-L)).shift, pun_echo, jac_pun_echo, neg_neg, h, pull_scale,
      smul_smul, smul_smul, ← exp_add, ← exp_add]
    rw [show -2 * (ell s x - 1 * -L) + L + L = -2 * ell s x by ring]
  cases s
  · have p : Periodic (toPair g .inner) (-L) := he
    simpa only [neg_neg] using p.neg
  · intro x
    simpa only [echo, neg_neg] using he x

public theorem toPair_agree (g : GField) {x : X 4} (hx : x ∈ over) :
    toPair g .inner x = pullMetric (cross .inner) (toPair g .outer) x := /-impl-/ by
  have e : pun .outer ∘ cross .inner =ᶠ[𝓝 x] pun .inner :=
    (continuous_rad.continuousAt.eventually (isOpen_Ioo.mem_nhds (over_rad hx))).mono
      fun y hy => pun_cross .inner hy.2 hy.1
  have ep : pun .outer (cross .inner x) = pun .inner x := e.self_of_nhds
  dsimp only [toPair, pullMetric]
  rw [ep, Mat.smul_pull, ← Mat.pull_mm, ← (ell_good 1 1).agree _ hx, ← jac_congr e,
    jac_comp (pun_cAt _ 1 _).diff1 (cross_cAt (over_rad hx).1).diff1]

/-- For a regular metric, the clock conditions suffice for the whole
two-cylinder compatibility package. -/
public theorem good_of_temporal
    (hreg : ∀ x : X 4, x ≠ 0 → CAt k g x)
    (hsymm : ∀ x : X 4, x ≠ 0 → (g x).Symm)
    (ht : ∀ s, ∀ x ∈ tube 1, Temporal (toPair g s x))
    (hb : ∀ x ∈ tube 1, 0.45 ≤ rad x → SwitchTime (toPair g .inner) .inner x) :
    Good k (toPair g) := /-impl-/ by
  refine ⟨fun s x hx => ?_, fun _ hx => toPair_agree g hx, hb⟩
  exact TemporalAt.of_symm (toPair_cAt s x (hreg _ (pun_ne_zero s x))) (ht s x hx)
    (Eventually.of_forall fun y => ((hsymm _ (pun_ne_zero s y)).pull _).smul _)

/-! ### Why the global clock is temporal

In the step zone the global time mixes `-exp(-τ)` and `exp(t)`. Along a
future direction, both `τ` and `t` advance. Moreover `r = τ+t` advances and
thus even the blend shifts toward the higher reading.
-/

-- begin internal

def Rises (f : ℝ → ℝ) := ∃ p : ℝ, HasDerivAt f p 0 ∧ 0 < p

def blend (a b : ℝ) := step (a + b) * exp b - (1 - step (a + b)) * exp (-a)

theorem blend_rises {a b : ℝ → ℝ} (ha : Rises a) (hb : Rises b) :
    Rises (fun t => blend (a t) (b t)) := by
  obtain ⟨u, a', hu⟩ := ha
  obtain ⟨v, b', hv⟩ := hb
  let d := deriv step (a 0 + b 0) * (u + v)
  have hd : HasDerivAt (fun t => step (a t + b t)) d 0 :=
    (step_cAt 1 _).diff1.hasDerivAt.comp 0 (a'.add b')
  refine ⟨_, (hd.mul b'.exp).sub ((hd.const_sub _).mul a'.neg.exp), ?_⟩
  have hd0 : 0 ≤ d := mul_nonneg (step_deriv_nonneg _) (add_pos hu hv).le
  have hpa : 0 ≤ 1 - step (a 0 + b 0) := pa_nonneg _
  suffices h : 0 < d * (exp (b 0) + exp (-a 0))
      + step (a 0 + b 0) * exp (b 0) * v + (1 - step (a 0 + b 0)) * exp (-a 0) * u by
    refine h.trans_eq ?_
    dsimp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
    ring
  rcases (step_nonneg (a 0 + b 0)).eq_or_lt with h | h
  · rw [← h]; positivity
  · positivity

theorem time_inner (x : X 4) : pun .inner x 0 = blend (x 0) (cross .inner x 0) := by
  rw [blend, cross_time, add_sub_cancel]
  rfl

theorem time_outer (x : X 4) : pun .outer x 0 = blend (cross .outer x 0) (x 0) := by
  rw [blend, cross_time, sub_add_cancel]
  simp only [pun, X.cons_zero, sub_sub_cancel]

theorem center_rises {p : ℝ → X 4} (hp : ContinuousAt p 0) (hx : rad (p 0) < 0.6)
    (hr : Rises (fun t => p t 0)) (s : Side) : Rises (fun t => pun s (p t) 0) := by
  obtain ⟨u, hd, hu⟩ := hr
  refine ⟨_, (((hd.const_mul s.sign).exp).mul_const s.sign).congr_of_eventuallyEq ?_, ?_⟩
  · exact (hp.eventually (near_center hx)).mono fun t ht => by
      dsimp only
      rw [center s ht]; rfl
  · cases s <;> rw [Side.sign]
    · simp only [neg_one_mul, mul_neg, mul_one, neg_neg]; positivity
    · positivity

theorem rises_iff (v : X 4) {F : X 4 → X 4} (c : CAt 1 F x) :
    Rises (fun t => F (x + t • v) 0) ↔ 0 < jac F x 0 ⬝ᵥ v := by
  change _ ↔ 0 < (jac F x).mv v 0
  rw [jac_mv]
  have d := hasDerivAt_pi.mp (c.diff1.along_line v) 0
  exact ⟨fun ⟨_, e, h⟩ => h.trans_eq (e.unique d), fun h => ⟨_, d, h⟩⟩

-- end internal

/-- The global time also serves as a good time in cylinder coordinates. -/
public theorem pun_isTime (h : Good k (toPair g)) (s : Side) {x : X 4} (hx : x ∈ tube 1) :
    IsTime (toPair g s x) dtCov (jac (pun s) x 0) := /-impl-/ by
  have ht := (h.good s x hx).temporal
  refine ht.isTime_iff.mpr fun v hv hn => ?_
  let p := fun t : ℝ => x + t • v
  have hp : HasDerivAt p v 0 := hasDerivAt_affine ..
  apply (rises_iff v (pun_cAt s 1 x)).mp
  have hr : Rises (fun t => p t 0) :=
    ⟨_, hasDerivAt_pi.mp hp 0, (ht.dot_pos hv hn).trans_eq (dtCov_dot _)⟩
  rcases lt_or_ge (rad x) 0.6 with d | d
  · exact center_rises hp.continuousAt (by simpa only [p, zero_smul, add_zero] using d) hr s
  have hx' : x ∈ over := ⟨by price only [d], hx⟩
  have hr' : Rises (fun t => cross s (p t) 0) :=
    (rises_iff v (cross_cAt (over_rad hx').1)).mpr
      ((ht.isTime_iff.mp (h.switch s hx')) v hv hn)
  cases s
  · simp only [time_inner]; exact blend_rises hr hr'
  · simp only [time_outer]; exact blend_rises hr' hr

/-- The metric in the global chart is good with the global time. -/
public theorem temporal_of_good (h : Good k (toPair g)) {x : X 4} (hx : x ≠ 0) :
    TemporalAt k g x := /-impl-/ by
  obtain ⟨s, z, hz, rfl⟩ := pun_cover hx
  have zc := tube_subset_chart hz
  have det := pun_det s zc
  let P := phys ell (toPair g) s
  have hP : TemporalAt k P z := (h.phys (ell_good k 1)).good s z hz
  let restored := fun u => (P u).pull (jac (pun s) u).inv
  have e (u : X 4) (hu : u ∈ chart) : g (pun s u) = restored u := by
    unfold restored P
    rw [phys_toPair, pullMetric, Mat.pull_inv_cancel _ (pun_det s hu)]
  refine TemporalAt.of_symm ?_ ?_ ?_
  · have c : CAt k restored (unpun s (pun s z)) := by
      rw [unpun_pun s zc]
      exact hP.smooth.pull ((jac_reg (pun_cAt s _ z)).matInv det)
    apply (c.chain (unpun_cAt s k zc)).congr
    rw [nhds_pun s zc, EventuallyEq, eventually_map]
    filter_upwards [isOpen_chart.mem_nhds zc] with u hu
    exact (e u hu).trans (congrArg restored (unpun_pun s hu)).symm
  · have t : IsTime (P z) dtCov (jac (pun s) z 0) :=
      (isTime_smul (exp_pos _)).mpr (pun_isTime h s hz)
    have idet : (jac (pun s) z).inv.det ≠ 0 := by rw [Mat.det_inv]; exact inv_ne_zero det
    have a := (hP.temporal.oriented t).pull idet
    have row (A : Mat 4) : A.tp.mv dtCov = A 0 := funext (A.tp.mv_axis_apply 0)
    rw [← row (jac _ _), ← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv det, Mat.tp_one, Mat.one_mv] at a
    rw [e z zc]; exact a
  · rw [nhds_pun s zc, eventually_map]
    filter_upwards [isOpen_chart.mem_nhds zc, hP.eventually_temporal] with u hu hu'
    rw [e u hu]; exact hu'.lorentz.symm.pull _

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
