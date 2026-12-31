module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
public import OAI.Probability.Langlands.GaussianDensity
import Mathlib.MeasureTheory.Integral.Gamma

/-! Intensity as a Gaussian scale mixture. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Probability.Langlands

open ProbabilityTheory Module
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gaussian density at precision s², for s positive. -/
def gaussKernel (s : ℝ) (z : E) : ℝ≥0∞ :=
  let n := finrank ℝ E
  ENNReal.ofReal (s^n * Real.exp (-(‖z‖^2/2) * s^2) / Real.sqrt (2*π)^n)

theorem measurable_gaussKernel [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun x : ℝ × E => gaussKernel x.1 x.2) := by
  unfold gaussKernel; fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem map_smul_stdGaussian {s : ℝ} (hs : 0 < s) :
    Measure.map (fun z => s⁻¹ • z) (stdGaussian E) =
      volume.withDensity (gaussKernel s) := by
  rw [stdGaussian_density, map_smul_withDensity (by fun_prop) (inv_ne_zero hs.ne')]
  congr 1
  funext z
  simp only [abs_inv, abs_of_pos hs, inv_pow, inv_inv, norm_smul, Real.norm_eq_abs,
    ← ENNReal.ofReal_mul (pow_nonneg hs.le _), gaussKernel, ← mul_div_assoc]
  rw [show -(s * ‖z‖)^2 / 2 = -(‖z‖^2/2) * s^2 by ring]

theorem map_prod_stdGaussian {μ : Measure ℝ} [SFinite μ]
    (h : ∀ᵐ s ∂μ, 0 < s) :
    Measure.map (fun x => x.1⁻¹ • x.2) (μ.prod (stdGaussian E)) =
      volume.withDensity (fun z => ∫⁻ s, gaussKernel s z ∂μ) := by
  ext t ht
  have hm : Measurable (fun x : ℝ × E => x.1⁻¹ • x.2) := by fun_prop
  rw [Measure.map_apply hm ht, Measure.prod_apply (hm ht), withDensity_apply _ ht,
    ← lintegral_lintegral_swap measurable_gaussKernel.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with s hs
  change (stdGaussian E) ((fun z => s⁻¹ • z) ⁻¹' t) = _
  rw [← Measure.map_apply (by fun_prop) ht, map_smul_stdGaussian hs, withDensity_apply _ ht]

private lemma gauss_int (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.sqrt (2*π) *
      (∫ s : ℝ in Ioi 0, s^n * Real.exp (-(r^2/2) * s^2) / Real.sqrt (2*π)^n) =
        intensityConst n / r^(n+1) := by
  have hb : 0 < r^2 / 2 := by positivity
  have h₁ : (r^2/2) ^ ((-((n : ℝ)+1))/2) = (Real.sqrt 2 / r)^(n+1) := by
    rw [show (-((n : ℝ)+1))/2 = -((1/2) * ↑(n+1 : ℕ)) by push_cast; ring,
      Real.rpow_neg hb.le, Real.rpow_mul_natCast hb.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr.le, ← inv_pow, inv_div]
  have h₂ : π ^ (((n : ℝ)-1)/2) = Real.sqrt π ^ n / Real.sqrt π := by
    rw [show ((n : ℝ)-1)/2 = 1/2 * n - 1/2 by ring,
      Real.rpow_sub Real.pi_pos, Real.rpow_mul_natCast Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have h := integral_rpow_mul_exp_neg_mul_rpow zero_lt_two
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) hb
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [integral_div, h, h₁, intensityConst, h₂, Real.sqrt_mul (by positivity), div_pow,
    pow_succ (Real.sqrt 2), mul_pow]
  field_simp
  exact Real.sq_sqrt (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lintegral_gaussKernel {z : E} (hz : z ≠ 0) :
    ENNReal.ofReal (Real.sqrt (2*π)) * (∫⁻ s in Ioi 0, gaussKernel s z) = ΛDensity z := by
  let f := fun s : ℝ =>
    s^(finrank ℝ E) * Real.exp (-(‖z‖^2/2) * s^2) / Real.sqrt (2*π)^(finrank ℝ E)
  have hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have : 0 < s := hs
    change 0 ≤ f s
    unfold f; positivity
  have h : Real.sqrt (2*π) * (∫ s in Ioi 0, f s) = _ :=
    gauss_int _ (norm_pos_iff.mpr hz)
  have hi : Integrable f (volume.restrict (Ioi 0)) := by
    by_contra he
    rw [integral_undef he, mul_zero] at h
    exact (div_pos (intensityConst_pos _) (pow_pos (norm_pos_iff.mpr hz) _)).ne h
  unfold gaussKernel
  change _ * (∫⁻ s in Ioi 0, ENNReal.ofReal (f s)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hf, ← ENNReal.ofReal_mul (by positivity), h]
  rfl

/-- Gaussian mixture formula. -/
theorem Λ_eq_gaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    Λ E = ENNReal.ofReal (Real.sqrt (2*π)) •
      Measure.map (fun x : ℝ × E => x.1⁻¹ • x.2)
        ((volume.restrict (Ioi 0)).prod (stdGaussian E)) := by
  have h : ∀ᵐ s : ℝ ∂volume.restrict (Ioi 0), 0 < s := ae_restrict_mem measurableSet_Ioi
  rw [map_prod_stdGaussian h, Λ_eq_withDensity, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  have : ∀ᵐ z : E ∂volume, z ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with z hz using (lintegral_gaussKernel hz).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
