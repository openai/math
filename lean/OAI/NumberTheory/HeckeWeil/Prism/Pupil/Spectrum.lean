module
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Axis
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# One-dimensional marginal of the limiting aperture measure
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Pupil

open MeasureTheory Real T OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace ENNReal

-- integral copied from OAI.NumberTheory.ExtendedRiemannHypothesis/Pressure/Measure/Radial
private theorem vertical {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / (π * (r ^ 2 + x ^ 2) ^ 2)) =
      ENNReal.ofReal (1 / (2 * r ^ 3)) := by
  have hd x := ((hasDerivAt_id' x).div_const r).arctan
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by dsimp; positivity)
  have hs : Function.Surjective (fun x => x / r) := fun y => ⟨y * r, mul_div_cancel_right₀ _ hr.ne'⟩
  calc
    _ = ∫⁻ θ in (fun x => arctan (x / r)) '' univ, ENNReal.ofReal (cos θ ^ 2 / (π * r ^ 3)) := by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
        (fun x _ => (hd x).hasDerivWithinAt) (hm.monotoneOn _), Measure.restrict_univ]
      refine lintegral_congr (fun x => ?_)
      rw [cos_sq_arctan, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      rw [image_univ, show range (fun x => arctan (x / r)) = _ from hs.range_comp arctan,
        range_arctan,
        restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((show Continuous _ from ?_).integrableOn_Ioc)
          (Eventually.of_forall fun _ => by dsimp; positivity), integral_div,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_cos_sq]
      · congr 1
        rw [cos_neg, cos_pi_div_two]
        field_simp
        ring
      · fun_prop

/-- Make a plane point. -/
def pair (p : ℝ × ℝ) : Plane :=
  WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)

theorem pair_norm (x y) : ‖pair (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem pair_m : MeasurePreserving pair volume volume :=
  (PiLp.volume_preserving_toLp _).comp ((volume_preserving_finTwoArrow ℝ).symm _)

@[fun_prop] theorem measurable_pair : Measurable pair := pair_m.measurable

theorem spectrum_density (q s τ) :
    spectrum q s τ = volume.withDensity fun x =>
      ∫⁻ y, ENNReal.ofReal (slice q s τ (pair (y, x))) := by
  ext A hA
  have mp : Measurable (fun z : Plane => z 1) := by fun_prop
  rw [spectrum, Measure.map_apply mp hA, lens,
    withDensity_apply _ (hA.preimage mp), withDensity_apply _ hA, ← pair_m.map_eq,
    setLIntegral_map (hA.preimage mp) (by fun_prop) measurable_pair]
  have p : pair ⁻¹' ((fun z : Plane => z 1) ⁻¹' A) = univ ×ˢ A := by
    ext; simp; rfl
  rw [p, Measure.volume_eq_prod, setLIntegral_prod_symm _ (by fun_prop), Measure.restrict_univ]

theorem spectrum_shift (q s τ) (c : ℝ) :
    spectrum q s τ {c} = 0 := by
  rw [spectrum_density]
  exact withDensity_absolutelyContinuous _ _ (by simp)

/-- Explicit star marginal. -/
theorem spectrum_star (τ) :
    spectrum 0 0 τ = volume.withDensity fun x =>
      ENNReal.ofReal (1 / (2 * ((x ^ 2 + τ ^ 2) ^ (3 / 2 : ℝ)))) := by
  rw [spectrum_density]
  apply withDensity_congr_ae
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  have hr : 0 < x ^ 2 + τ ^ 2 := by positivity
  have e : (x ^ 2 + τ ^ 2) ^ (3 / 2 : ℝ) = (√(x ^ 2 + τ ^ 2)) ^ 3 := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul_natCast hr.le]
    norm_num
  rw [e, ← vertical (sqrt_pos_of_pos hr)]
  refine lintegral_congr fun y => ?_
  rw [slice_radial, scaled, ite_eq_left rfl, starBeta, radius, pair_norm,
    show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (by positivity), sq_sqrt hr.le,
    show τ ^ 2 + (y ^ 2 + x ^ 2) = x ^ 2 + τ ^ 2 + y ^ 2 by ring]

end Pupil
end OAI.NumberTheory.HeckeWeil.Prism
