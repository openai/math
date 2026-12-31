module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Rounded positive part and maximum

`ramp d`: smooth upper approximation to positive part. Hence
`blend d` for smooth maximum (constructed with it); `blend_oracle`
records how differentiation respects near-active inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fillet

set_option autoImplicit false

open Filter Topology Real Set intervalIntegral

/-- Smooth `max 0 x`, exact when d ≤ |x|. Assume d > 0. -/
def ramp (d x : ℝ) := ∫ t in -d..x, smoothTransition ((t/d+1)/2)

variable {d x y : ℝ} {n : ℕ∞}

private lemma rhs (d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t => smoothTransition ((t/d+1)/2)) :=
  smoothTransition.contDiff.comp (((contDiff_id.div_const d).add contDiff_const).div_const 2)

lemma hasDerivAt_ramp (d x : ℝ) :
    HasDerivAt (ramp d) (smoothTransition ((x/d+1)/2)) x :=
  ((rhs d).continuous.integral_hasStrictDerivAt _ _).hasDerivAt

lemma ramp_smooth (d : ℝ) : ContDiff ℝ n (ramp d) := by
  refine ContDiff.of_le (contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hasDerivAt_ramp d x).differentiableAt, ?_⟩) (by exact_mod_cast le_top)
  rw [funext fun x => (hasDerivAt_ramp d x).deriv]
  exact rhs d

lemma deriv_ramp_mem (d x : ℝ) : deriv (ramp d) x ∈ Icc 0 1 := by
  rw [(hasDerivAt_ramp d x).deriv]
  exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma ramp_mono (d : ℝ) : Monotone (ramp d) :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_ramp d x).differentiableAt)
    (fun x => (deriv_ramp_mem d x).1)

lemma trans_symm (t : ℝ) : smoothTransition t + smoothTransition (1-t) = 1 := by
  rw [smoothTransition, smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1-t)),
    ← add_div, div_self (smoothTransition.pos_denom _).ne']

lemma ramp_neg (d x : ℝ) : ramp d (-x) = ramp d x - x := by
  have h (t : ℝ) : HasDerivAt (fun x => ramp d (-x) - (ramp d x - x)) 0 t := by
    refine (((hasDerivAt_ramp d (-t)).comp t (hasDerivAt_id' t).neg).sub
      ((hasDerivAt_ramp d t).sub (hasDerivAt_id' t))).congr_deriv ?_
    rw [show (-t/d+1)/2 = 1 - (t/d+1)/2 by ring, mul_neg_one, sub_eq_zero,
      neg_eq_iff_eq_neg, neg_sub, eq_sub_iff_add_eq', trans_symm]
  have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x 0
  rw [neg_zero, sub_zero, sub_self] at this
  exact sub_eq_zero.mp this

lemma ramp_inc (d : ℝ) (h : x ≤ y) : ramp d y - ramp d x ∈ Icc 0 (y-x) := by
  have a := ramp_mono d (neg_le_neg h)
  rw [ramp_neg, ramp_neg] at a
  exact ⟨sub_nonneg.mpr (ramp_mono d h), by linarith only [a]⟩

variable (hd : 0 < d)
include hd

lemma ramp_eq_zero : ramp d x = 0 ↔ x ≤ -d := by
  have pos {x : ℝ} : 0 < (x/d+1)/2 ↔ -d < x := by
    rw [div_pos_iff_of_pos_right zero_lt_two, ← neg_lt_iff_pos_add, lt_div_iff₀ hd, neg_one_mul]
  refine ⟨fun h => le_of_not_gt fun hx => (integral_pos hx (rhs d).continuous.continuousOn
    (fun _ _ => smoothTransition.nonneg _) ⟨x, ⟨hx.le, le_rfl⟩,
      smoothTransition.pos_of_pos (pos.mpr hx)⟩).ne' h, fun hx => ?_⟩
  refine (integral_congr (g := fun _ => 0) ?_).trans integral_zero
  rw [uIcc_of_ge hx]
  exact fun _ ht => smoothTransition.zero_of_nonpos (not_lt.mp (mt pos.mp ht.2.not_gt))

lemma ramp_nonneg (x : ℝ) : 0 ≤ ramp d x := by
  rcases le_total x (-d) with h | h
  · exact ((ramp_eq_zero hd).mpr h).ge
  · exact (le_of_eq integral_same.symm).trans (ramp_mono d h)

lemma le_ramp (x : ℝ) : x ≤ ramp d x :=
  sub_nonneg.mp (ramp_neg d x ▸ ramp_nonneg hd (-x))

lemma ramp_eq_self : ramp d x = x ↔ d ≤ x := by
  rw [← sub_eq_zero, ← ramp_neg, ramp_eq_zero hd, neg_le_neg_iff]

lemma ramp_le_width (h : x ≤ d) : ramp d x ≤ d :=
  (ramp_mono d h).trans ((ramp_eq_self hd).mpr le_rfl).le

/-- Smooth max at scale d. -/
def blend (d a b : ℝ) := a + ramp d (b-a)

omit hd in
lemma blend_comm (d a b : ℝ) : blend d a b = blend d b a := by
  rw [blend, blend, ← neg_sub a b, ramp_neg]
  abel

lemma left_le_blend (a b : ℝ) : a ≤ blend d a b :=
  le_add_of_nonneg_right (ramp_nonneg hd _)

lemma right_le_blend (a b : ℝ) : b ≤ blend d a b :=
  (left_le_blend hd b a).trans (blend_comm ..).le

lemma blend_left (h : y-x ≤ -d) : blend d x y = x :=
  add_eq_left.mpr ((ramp_eq_zero hd).mpr h)

lemma blend_cases (a b : ℝ) : blend d a b = a ∨ blend d a b ≤ b + d := by
  rcases le_total (a-b) d with h | h
  · rw [blend_comm]
    exact .inr (add_le_add_right (ramp_le_width hd h) _)
  · exact .inl (blend_left hd (by rwa [← neg_sub a b, neg_le_neg_iff]))

lemma ramp_bounds (x : ℝ) : max 0 x ≤ ramp d x ∧ ramp d x ≤ max 0 (x+d) :=
  ⟨max_le (ramp_nonneg hd _) (le_ramp hd _), by
    have h := blend_cases hd 0 x
    rw [blend, sub_zero, zero_add] at h
    exact le_max_iff.mpr (h.imp le_of_eq id)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : E} {f g : E → ℝ}

omit hd in
lemma blend_smooth (d : ℝ) (hf : ContDiffAt ℝ n f z) (hg : ContDiffAt ℝ n g z) :
    ContDiffAt ℝ n (fun x => blend d (f x) (g x)) z :=
  hf.add ((ramp_smooth d).contDiffAt.comp z (hg.sub hf))

/-- A blended derivative dominates the derivative of one of the inputs,
and that input attains the blended value up to d. -/
lemma blend_oracle (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : E) :
    let w x := blend d (f x) (g x)
    (w z - d ≤ f z ∧ fderiv ℝ f z v ≤ fderiv ℝ w z v) ∨
    (w z - d ≤ g z ∧ fderiv ℝ g z v ≤ fderiv ℝ w z v) := by
  wlog h : fderiv ℝ f z v ≤ fderiv ℝ g z v generalizing f g
  · rw [show (fun x => blend d (f x) (g x)) = _ from funext fun _ => blend_comm ..]
    exact (this hg hf (le_of_not_ge h)).symm
  intro w
  rcases le_or_gt (g z - f z) d with near | far
  · refine .inl ⟨sub_le_iff_le_add.mpr (add_le_add le_rfl (ramp_le_width hd near)), ?_⟩
    have de := hf.hasFDerivAt.add ((hasDerivAt_ramp d _).comp_hasFDerivAt z
      (hg.hasFDerivAt.sub hf.hasFDerivAt))
    rw [show fderiv ℝ w z = _ from de.fderiv]
    exact le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr h))
  · have e : w =ᶠ[𝓝 z] g :=
      ((hg.continuousAt.sub hf.continuousAt).eventually (le_mem_nhds far)).mono fun _ ge =>
        (blend_comm ..).trans (blend_left hd (by rw [← neg_sub, neg_le_neg_iff]; exact ge))
    exact .inr ⟨(sub_le_self _ hd.le).trans e.eq_of_nhds.le, by rw [e.fderiv_eq]⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fillet
