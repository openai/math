module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import OAI.NumberTheory.HeckeWeil.Window.Direction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tail integrability on a physical strip (inverse-square, off the axis)
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor Set

open MeasureTheory Real

lemma volume_plane : MeasurePreserving (fun z : ℝ × ℝ => !₂[z.1, z.2]) :=
  (PiLp.volume_preserving_toLp _).comp ((volume_preserving_finTwoArrow ℝ).symm _)

lemma plane_norm_sq (z : Plane) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma integrable_inv_sq_add_sq {L : ℝ} (hL : L ≠ 0) :
    Integrable (fun x => (x ^ 2 + L ^ 2)⁻¹) := by
  refine ((integrable_inv_one_add_sq.comp_div hL).mul_const (L ^ 2)⁻¹).congr ?_
  exact .of_forall fun x => by field_simp; ring

lemma measurableSet_vertical {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {z : Plane | z 1 ∈ S} :=
  hS.preimage (by fun_prop : Measurable (fun z : Plane => z 1))

lemma integrableOn_strip {L : ℝ} (hL : 0 < L) (U : ℝ) :
    IntegrableOn (fun z : Plane => (‖z‖ ^ 2)⁻¹) {z : Plane | z 1 ∈ Icc L U} := by
  have hi : Integrable ((Icc L U).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrable_const _)
  have hs := measurableSet_vertical (show MeasurableSet (Icc L U) from measurableSet_Icc)
  apply (integrable_indicator_iff hs).mp
  refine (volume_plane.integrable_comp ((by fun_prop :
    Measurable (fun z : Plane => (‖z‖ ^ 2)⁻¹)).indicator hs).aestronglyMeasurable).mp ?_
  refine ((integrable_inv_sq_add_sq hL.ne').mul_prod hi).mono' ?_ (.of_forall ?_)
  · exact (((by fun_prop : Measurable (fun z : Plane => (‖z‖ ^ 2)⁻¹)).indicator hs).comp
      volume_plane.measurable).aestronglyMeasurable
  · rintro ⟨x, y⟩
    by_cases h : y ∈ Icc L U
    · have hxy : (x ^ 2 + y ^ 2)⁻¹ ≤ (x ^ 2 + L ^ 2)⁻¹ := by gcongr; exact h.1
      simpa [-mem_Icc, indicator, h, plane_norm_sq,
        abs_of_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y))] using hxy
    · simp [-mem_Icc, indicator, h]

lemma integrableOn_strip_beta {L : ℝ} (hL : 0 < L) (U : ℝ) :
    IntegrableOn (fun z : Plane => ‖z‖ ^ 2 * (1 / (π * ‖z‖ ^ 4))) {z : Plane | z 1 ∈ Icc L U} := by
  refine ((integrableOn_strip hL U).integrable.mul_const π⁻¹).congr (.of_forall fun z => ?_)
  by_cases h : ‖z‖ = 0
  · simp [h]
  · field_simp

end OAI.NumberTheory.HeckeWeil.Win.Phys
