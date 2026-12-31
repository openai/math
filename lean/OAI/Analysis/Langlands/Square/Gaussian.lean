module

public import OAI.Probability.Langlands.GaussianDensity
public import OAI.Analysis.Langlands.Square.Polar
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Gamma

/-! Second Gaussian moments in square polar coordinates. -/

public section

namespace OAI.Analysis.Langlands.Square

open Probability.Langlands

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Real

private lemma radial_integral (t : ℝ) :
    ∫⁻ r : ℝ in Ioi 0,
      ENNReal.ofReal (r ^ 3 * Real.exp (- ((1+t^2)/2 * r^2)) / (2*π)) =
      ENNReal.ofReal (density t) := by
  have hb : 0 < (1+t^2)/2 := by positivity
  have h := integral_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (0:ℝ) < 2) (by norm_num : (-1:ℝ) < 3) hb
  norm_num at h
  have e : ∫ r : ℝ in Ioi 0, r ^ 3 * Real.exp (- ((1+t^2)/2 * r^2)) / (2*π) = density t := by
    rw [integral_div, h, density]
    field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal, e]
  · by_contra hn
    rw [integral_undef hn] at e
    exact (density_pos t).ne e
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 < r at hr
    change 0 ≤ _
    positivity

lemma integral_stdGaussian {f : ℂ → ℝ} (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (hh : ∀ (r : ℝ), 0 < r → ∀ z, f (r • z) = r^2 * f z) :
    ∫ z, f z ∂(stdGaussian ℂ) = area * ∫ a, f (dir a) ∂ω := by
  rw [← ENNReal.toReal_ofReal area_pos.le, ← smul_eq_mul,
    ← integral_smul_measure, area_smul_omega,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hn) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => hn _)
      (by apply Measurable.aestronglyMeasurable; fun_prop)]
  congr 1
  rw [stdGaussian_density, Complex.finrank_real_complex, Real.sq_sqrt (by positivity),
    angles_eq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_ray (by fun_prop)]
  refine lintegral_congr fun a => ?_
  rw [Pi.mul_apply, ← radial_integral,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0 < r at hr
  simp only [Pi.mul_apply, ray, hh r hr, norm_smul, Real.norm_of_nonneg hr.le, mul_pow,
    norm_dir_sq]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring_nf

end OAI.Analysis.Langlands.Square
