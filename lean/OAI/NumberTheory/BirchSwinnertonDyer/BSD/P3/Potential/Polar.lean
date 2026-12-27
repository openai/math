module
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Disk integration via circle averages
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Real Asymptotics Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

variable {f : ℂ → ℝ} {R : ℝ} {c : ℂ}

private theorem integrable_polar (hf : Integrable f) :
    IntegrableOn (fun p => p.1 * f (Complex.polarCoord.symm p)) polarCoord.target volume := by
  have hs := polarCoord.open_target.measurableSet
  have hf' := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hf
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn _).mp hf'.integrableOn
  refine h.congr_fun (fun p hp => ?_) hs
  dsimp
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  rfl

private theorem coord (c : ℂ) (p : ℝ × ℝ) :
    c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
  simp [circleMap, Complex.exp_mul_I]

theorem polar_integral (hf : Integrable f) (c : ℂ) :
    (∫ z, f z) = ∫ r in Ioi (0 : ℝ), 2 * π * r * circleAverage f c r ∧
    IntegrableOn (fun r => 2 * π * r * circleAverage f c r) (Ioi 0) ∧
    (∀ᵐ r ∂(volume.restrict (Ioi 0)), CircleIntegrable f c r) := by
  let g := fun p : ℝ × ℝ => p.1 * f (circleMap c p.1 p.2)
  have hμ : volume.restrict polarCoord.target =
      (volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π)) := by
    rw [Measure.prod_restrict]; rfl
  have hf' := (measurePreserving_add_left volume c).integrable_comp_of_integrable hf
  have hg : Integrable g ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) := by
    simpa only [IntegrableOn, comp_apply, coord, hμ] using integrable_polar hf'
  have hper (r) : Periodic (fun x => f (circleMap c r x)) (2 * π) := by
    intro x
    exact congrArg f (periodic_circleMap c r x)
  have hπ : -π ≤ π := by linarith [pi_pos]
  have ht : -π + 2 * π = π := by ring
  have he (r) : (∫ x in Ioo (-π) π, g (r, x)) = 2 * π * r * circleAverage f c r := by
    dsimp [g]
    have h := (hper r).intervalIntegral_add_eq (-π) 0
    rw [zero_add, ht, intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo] at h
    rw [integral_const_mul, h, circleAverage_def, smul_eq_mul]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_add_left_eq_self f c, ← Complex.integral_comp_polarCoord_symm]
    simp_rw [smul_eq_mul, coord, hμ]
    rw [integral_prod g hg]
    simp_rw [he]
  · simpa only [he, IntegrableOn] using hg.integral_prod_left
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hg.prod_right_ae] with r hr hg'
    have h := (hper r).intervalIntegrable_iff (t₁ := 0) (t₂ := -π)
    rw [zero_add, ht, intervalIntegrable_iff_integrableOn_Ioc_of_le hπ,
      integrableOn_Ioc_iff_integrableOn_Ioo] at h
    exact h.mpr ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (ne_of_gt hr)) _).mp hg')

theorem polar_closedBall (hf : IntegrableOn f (closedBall c R)) :
    (∫ z in closedBall c R, f z) = ∫ r in Ioc 0 R, 2 * π * r * circleAverage f c r ∧
    IntegrableOn (fun r => 2 * π * r * circleAverage f c r) (Ioc 0 R) ∧
    (∀ᵐ r ∂(volume.restrict (Ioc 0 R)), CircleIntegrable f c r) := by
  let g := (closedBall c R).indicator f
  have hi : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr hf
  obtain ⟨a, b, d⟩ := polar_integral hi c
  have he {r} (hr : r ∈ Ioc 0 R) : EqOn g f (sphere c |r|) := by
    intro z hz
    apply indicator_of_mem
    rw [mem_closedBall, mem_sphere.mp hz, abs_of_pos hr.1]
    exact hr.2
  have hh : EqOn (fun r => 2 * π * r * circleAverage g c r)
      (fun r => 2 * π * r * circleAverage f c r) (Ioc 0 R) := fun _ hr =>
    congrArg (_ * ·) (circleAverage_congr_sphere (he hr))
  have hs : Ioc 0 R ⊆ Ioi 0 := fun _ hr => hr.1
  refine ⟨?_, (b.mono_set hs).congr_fun hh measurableSet_Ioc, ?_⟩
  · rw [← integral_indicator measurableSet_closedBall, a,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs]
    · exact setIntegral_congr_fun measurableSet_Ioc hh
    · rintro r ⟨hr, hn⟩
      have hz : EqOn g (fun _ => 0) (sphere c |r|) := by
        intro z hz
        apply indicator_of_notMem
        rw [mem_closedBall, mem_sphere.mp hz, abs_of_pos hr]
        exact fun h => hn ⟨hr,h⟩
      rw [circleAverage_congr_sphere hz, circleAverage_const, mul_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      d.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))] with r hr hd
    unfold CircleIntegrable at *
    have hx : (fun x => g (circleMap c r x)) = (fun x => f (circleMap c r x)) :=
      funext fun x => he hr (circleMap_mem_sphere' _ _ _)
    rwa [← hx]

theorem polar_area (hR : 0 ≤ R) (b : ℝ) :
    (∫ r in Ioc 0 R, 2 * π * r * b) = π * R^2 * b := by
  rw [integral_mul_const, integral_const_mul, ← intervalIntegral.integral_of_le hR, integral_id]
  ring

theorem area_submean (hR : 0 ≤ R) (hf : IntegrableOn f (closedBall c R)) {b : ℝ}
    (h : ∀ᵐ r ∂(volume.restrict (Ioc 0 R)), b ≤ circleAverage f c r) :
    π * R^2 * b ≤ ∫ z in closedBall c R, f z := by
  rw [(polar_closedBall hf).1, ← polar_area hR b]
  refine integral_mono_ae (Continuous.integrableOn_Ioc (by fun_prop)) (polar_closedBall hf).2.1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h] with r hr hh
  have : 0 < r := hr.1
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
