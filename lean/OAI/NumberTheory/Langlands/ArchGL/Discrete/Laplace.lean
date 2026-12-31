module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A half-line Laplace integral for discrete series vectors
-/

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Complex Set Filter MeasureTheory
open scoped Topology

public theorem integral_laplace (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ in Ioi 0, (x : ℂ) ^ k * exp (-z * x) = k.factorial / z ^ (k + 1) := by
  let f (j : ℕ) (x : ℝ) := (x : ℂ) ^ j * exp (-z * x)
  change ∫ x : ℝ in Ioi 0, f k x = _
  have norm (j : ℕ) (x : ℝ) (hx : 0 < x) :
      x ^ (j : ℝ) * Real.exp (-z.re * x) = ‖f j x‖ := by
    simp [f, norm_exp, abs_of_pos hx]
  have integ (j : ℕ) : IntegrableOn (f j) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (j : ℝ)) (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) zero_lt_one hz
    simp only [Real.rpow_one] at h
    refine h.mono' (by unfold f; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (norm j x hx).ge
  have lim (j : ℕ) : Tendsto (f j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) _ hz).congr'
      (by filter_upwards [eventually_gt_atTop 0] using norm j)
  induction k with
  | zero =>
    simpa [f] using integral_exp_mul_complex_Ioi (a := -z) (by simpa) 0
  | succ k ih =>
    have der (x : ℝ) (_ : x ∈ Ici 0) :
        HasDerivAt (f (k + 1)) (((k : ℂ) + 1) * f k x - z * f (k + 1) x) x := by
      have d := Complex.ofRealCLM.hasDerivAt (x := x)
      convert! (d.pow (k + 1)).mul ((d.const_mul (-z)).cexp) using 1
      simp [f]; ring
    have a := (integ k).const_mul ((k : ℂ) + 1)
    have b := (integ (k + 1)).const_mul z
    have ft := integral_Ioi_of_hasDerivAt_of_tendsto' der (a.sub b) (lim _)
    have f0 : f (k + 1) 0 = 0 := by simp [f]
    rw [integral_sub a b, integral_const_mul, integral_const_mul, ih, f0, sub_zero,
      sub_eq_zero] at ft
    have hzn : z ≠ 0 := by rintro rfl; simp at hz
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ _ (k + 1),
      ← div_div, mul_div_assoc, ft, mul_div_cancel_left₀ _ hzn]

end OAI.NumberTheory.Langlands.ArchGL.Discrete
