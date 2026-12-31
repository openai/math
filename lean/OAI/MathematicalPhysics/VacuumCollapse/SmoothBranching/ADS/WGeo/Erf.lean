module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Error function

For the belt-scale limits of the radial observation
(ADS §H, stability).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ContDiff Real Topology

/-- The error function (odd, with limits -1 and 1). -/
def erf (x : ℝ) : ℝ := (2 / √π) * ∫ y in (0 : ℝ)..x, Real.exp (-(y ^ 2))

@[simp] theorem erf_zero : erf 0 = 0 := by
  simp only [erf, intervalIntegral.integral_same, mul_zero]

@[simp] theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    (fun y => Real.exp (-(y ^ 2)))
  simp only [neg_sq, neg_zero] at h
  rw [erf, erf, h, intervalIntegral.integral_symm, mul_neg]

private theorem smooth : ContDiff ℝ ∞ (fun y : ℝ => Real.exp (-(y ^ 2))) :=
  (contDiff_id.pow 2).neg.exp

theorem hasDerivAt_erf (x : ℝ) :
    HasDerivAt erf ((2 / √π) * Real.exp (-(x ^ 2))) x :=
  (intervalIntegral.integral_hasDerivAt_right
    (smooth.continuous.intervalIntegrable ..)
    (smooth.continuous.stronglyMeasurableAtFilter ..)
    smooth.continuous.continuousAt).const_mul _

theorem deriv_erf (x : ℝ) : deriv erf x = (2 / √π) * Real.exp (-(x ^ 2)) :=
  (hasDerivAt_erf x).deriv

theorem contDiff_erf : ContDiff ℝ ∞ erf := by
  rw [contDiff_infty_iff_deriv, funext deriv_erf]
  exact ⟨fun x => (hasDerivAt_erf x).differentiableAt, contDiff_const.mul smooth⟩

theorem strictMono_erf : StrictMono erf := by
  apply strictMono_of_deriv_pos
  intro x
  rw [deriv_erf]
  exact mul_pos (div_pos zero_lt_two (Real.sqrt_pos_of_pos Real.pi_pos)) (Real.exp_pos _)

theorem tendsto_erf_atTop : Tendsto erf atTop (𝓝 1) := by
  have ht := (intervalIntegral_tendsto_integral_Ioi 0
    (integrable_exp_neg_mul_sq zero_lt_one).integrableOn tendsto_id).const_mul (2 / √π)
  rw [integral_gaussian_Ioi, div_one, div_mul_div_comm, mul_comm 2,
    div_self (mul_ne_zero (Real.sqrt_pos_of_pos Real.pi_pos).ne' two_ne_zero)] at ht
  simp only [neg_one_mul] at ht
  exact ht

theorem erf_lt_one (x : ℝ) : erf x < 1 :=
  (strictMono_erf (lt_add_one x)).trans_le
    (strictMono_erf.monotone.ge_of_tendsto tendsto_erf_atTop _)

theorem abs_erf_lt_one (x : ℝ) : |erf x| < 1 :=
  abs_lt.mpr ⟨neg_lt.mp ((erf_neg x).symm.le.trans_lt (erf_lt_one _)), erf_lt_one _⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
