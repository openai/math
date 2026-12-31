module

public import OAI.Analysis.Langlands.Square.Polar
public import OAI.NumberTheory.Langlands.Bose.Liquid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Slice liquid and square polar coordinates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace OAI.Analysis.Langlands.Square

open NumberTheory.Langlands.Bose

/-- Substitute negative log radius on the positive ray. -/
lemma lintegral_log_radius (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi 0, f r = ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) * f (Real.exp (-s)) := by
  have hi : (fun s => Real.exp (-s)) '' univ = Ioi 0 := by
    ext r
    constructor
    · rintro ⟨s, -, rfl⟩
      exact Real.exp_pos _
    · intro hr
      exact ⟨-Real.log r, trivial, by simpa using Real.exp_log hr⟩
  have hd (s : ℝ) (_ : s ∈ @univ ℝ) :
      HasDerivWithinAt (fun t => Real.exp (-t)) (-Real.exp (-s)) univ s := by
    simpa using (hasDerivAt_id' s).neg.exp.hasDerivWithinAt (s := univ)
  rw [← hi, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd
    ((Real.exp_injective.comp neg_injective).injOn)]
  simp

def radialLiquid : Measure Xi :=
  rays.withDensity (fun p => ENNReal.ofReal ((radius p ^ 2)⁻¹))

lemma area_rays_eq : ENNReal.ofReal area • rays =
    (perimeter.prod volume).withDensity (fun p => ENNReal.ofReal (density p.1.2)) := by
  rw [rays, ← Measure.prod_smul_left, area_smul_omega, angles_eq,
    prod_withDensity_left (by fun_prop)]

private lemma kernel_ray (a : Angle) {r : ℝ} (hr : 0 < r) :
    r * (r * kernel3 ‖ray (a,r)‖) = density a.2 * (r^2)⁻¹ := by
  simp only [kernel3, ray, norm_smul, Real.norm_of_nonneg hr.le, density,
    show 4 = 2*2 from rfl, pow_mul, mul_pow, norm_dir_sq]
  field_simp

lemma lintegral_slice {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂slice =
      ENNReal.ofReal area * ∫⁻ p, ENNReal.ofReal ((radius p ^ 2)⁻¹) * f (coord p) ∂rays := by
  rw [slice, lintegral_withDensity_eq_lintegral_mul _ (by unfold kernel3; fun_prop) hf,
    lintegral_ray (by unfold kernel3; fun_prop)]
  rw [← smul_eq_mul (ENNReal.ofReal area), ← lintegral_smul_measure, area_rays_eq,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun a => ?_
  rw [lintegral_log_radius]
  refine lintegral_congr fun s => ?_
  let r := Real.exp (-s)
  have hr : 0 < r := Real.exp_pos _
  change ENNReal.ofReal r * (ENNReal.ofReal r *
    (ENNReal.ofReal (kernel3 _) * f (coord (a,s)))) =
    ENNReal.ofReal (density a.2) * (ENNReal.ofReal ((r^2)⁻¹) * f (coord (a,s)))
  rw [← mul_assoc (ENNReal.ofReal r) _ (f _), ← mul_assoc _ _ (f _),
    ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul hr.le, kernel_ray _ hr,
    ENNReal.ofReal_mul (density_pos _).le, mul_assoc]

lemma map_radialLiquid : ENNReal.ofReal area • radialLiquid.map coord = slice := by
  ext s hs
  have e := lintegral_slice (measurable_const (a := (1 : ℝ≥0∞)) |>.indicator hs)
  rw [lintegral_indicator hs, setLIntegral_one] at e
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply continuous_coord.measurable hs,
    radialLiquid, withDensity_apply _ (continuous_coord.measurable hs),
    ← lintegral_indicator (continuous_coord.measurable hs), e]
  congr 1
  refine lintegral_congr fun p => ?_
  simp [indicator, mul_ite]
  rfl

private lemma den : Measurable (fun p => ((radius p ^ 2)⁻¹).toNNReal) := by fun_prop

private lemma den_smul (p : Xi) (x : ℝ) :
    ((radius p ^ 2)⁻¹).toNNReal • x = x / radius p ^ 2 := by
  rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul, div_eq_inv_mul]

lemma integrable_slice_iff {f : ℂ → ℝ} (hf : Measurable f) :
    Integrable f slice ↔ Integrable (fun p => f (coord p) / radius p ^ 2) rays := by
  rw [← map_radialLiquid,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr area_pos).ne' ENNReal.ofReal_ne_top,
    integrable_map_measure hf.aestronglyMeasurable continuous_coord.measurable.aemeasurable,
    radialLiquid]
  simp only [ENNReal.ofReal]
  rw [integrable_withDensity_iff_integrable_smul den]
  simp only [den_smul, Function.comp_apply]

lemma integral_slice {f : ℂ → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂slice = area * ∫ p, f (coord p) / radius p ^ 2 ∂rays := by
  rw [← map_radialLiquid, integral_smul_measure, ENNReal.toReal_ofReal area_pos.le,
    integral_map continuous_coord.measurable.aemeasurable hf.aestronglyMeasurable,
    radialLiquid]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul den, smul_eq_mul]
  simp only [den_smul]

end OAI.Analysis.Langlands.Square
