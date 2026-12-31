module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.Euclidean
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Damping estimates

Elementary tools for the damping semigroup of a bounded generator,
as used in the discount estimates of ADS `hstable`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def damping (A : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp ((-t) • A)

variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem damping_zero (A : E →L[ℝ] E) : damping A 0 = 1 := by
  rw [damping, neg_zero, zero_smul, NormedSpace.exp_zero]

theorem damping_add (A : E →L[ℝ] E) (t u : ℝ) :
    damping A (t+u) = damping A t * damping A u := by
  rw [damping, neg_add, add_smul]
  have h (x : E →L[ℝ] E) : x ∈ Metric.eball 0 (NormedSpace.expSeries ℝ (E →L[ℝ] E)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  exact NormedSpace.exp_add_of_commute_of_mem_ball
    (((Commute.refl _).smul_left _).smul_right _) (h _) (h _)

theorem damping_deriv (A : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (damping A) (-(A * damping A t)) t := by
  unfold damping
  simpa only [neg_smul, smul_neg, neg_mul]
    using hasDerivAt_exp_smul_const' (-A) t

theorem damping_apply_deriv (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun t => damping A t x) (-A (damping A t x)) t :=
  (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt t (damping_deriv A t)

variable {A : E →L[ℝ] E} {b t : ℝ}

theorem damping_bound
    (h : ∀ x, b * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ) (ht : 0 ≤ t) (x : E) :
    ‖damping A t x‖ ≤ Real.exp (-b*t) * ‖x‖ := by
  have ha : Antitone (fun u => Real.exp (2*b*(u-t)) * ‖damping A u x‖^2) := by
    refine antitone_of_hasDerivAt_nonpos
      (fun u => ((((hasDerivAt_id' u).sub_const t).const_mul (2*b)).exp).mul
        (damping_apply_deriv A x u).norm_sq) ?_
    intro u
    beta_reduce
    rw [inner_neg_right, Pi.zero_apply]
    linear_combination
      2 * Real.exp (2*b*(u-t)) * h (damping A u x)
  have hh := ha ht
  beta_reduce at hh
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, damping_zero,
    one_apply_eq_self,
    show 2*b*(0-t) = -b*t + -b*t by ring, Real.exp_add, ← sq, ← mul_pow] at hh
  exact le_of_sq_le_sq hh (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

theorem damping_sub
    (h : ∀ x, b * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (x : E) :
    ‖damping A t x - x‖ ≤ ‖A‖ * ‖x‖ * t := by
  have hbound (u : ℝ) (hu : u ∈ Set.Ico 0 t) :
      ‖-A (damping A u x)‖ ≤ ‖A‖ * ‖x‖ := by
    have he : Real.exp (-b*u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hu.1)
    rw [norm_neg]
    apply (A.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left ((damping_bound h hu.1 x).trans
      (mul_le_of_le_one_left (norm_nonneg _) he)) (norm_nonneg _)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (damping_apply_deriv A x u).hasDerivWithinAt) hbound t ⟨ht, le_rfl⟩
  simpa only [damping_zero, one_apply_eq_self, sub_zero] using hm

theorem damping_quad
    (h : ∀ x, b * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (x : E) :
    ‖x - damping A t x - t • A x‖ ≤ ‖A‖ * (‖A‖ * ‖x‖ * t) * t := by
  have hd (u : ℝ) : HasDerivAt (fun u => x - damping A u x - u • A x)
      (A (damping A u x - x)) u := by
    simpa only [map_sub, neg_neg, one_smul] using!
      ((damping_apply_deriv A x u).const_sub x).sub ((hasDerivAt_id' u).smul_const (A x))
  have hbound (u : ℝ) (hu : u ∈ Set.Ico 0 t) :
      ‖A (damping A u x - x)‖ ≤ ‖A‖ * (‖A‖ * ‖x‖ * t) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((damping_sub h hb hu.1 x).trans
      (mul_le_mul_of_nonneg_left hu.2.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
      (norm_nonneg _))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (hd u).hasDerivWithinAt) hbound t ⟨ht, le_rfl⟩
  simpa only [damping_zero, one_apply_eq_self, sub_self, zero_smul, sub_zero] using hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
