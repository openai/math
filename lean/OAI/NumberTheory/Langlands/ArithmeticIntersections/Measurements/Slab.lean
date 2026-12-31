module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
import OAI.NumberTheory.Langlands.Bose.Slab
import OAI.NumberTheory.Langlands.Tensor.Gaussian
import OAI.NumberTheory.Langlands.Tensor.Support

/-!
# Integrals on frequency slabs

Convenience lemmas from `Bose.Slab`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open _root_.MeasureTheory Tensor
open scoped RealInnerProductSpace

variable {u : Plane} {a b : ℝ}

theorem isOpen_slab : IsOpen (slab u a b) :=
  isOpen_Ioo.preimage (by fun_prop)

theorem measurableSet_slab : MeasurableSet (slab u a b) := isOpen_slab.measurableSet

theorem ae_abs_inner_ne (hu : u ≠ 0) (a : ℝ) :
    ∀ᵐ q ∂Λ Plane, |⟪u,q⟫| ≠ a :=
  Bose.ae_abs_inner_ne hu a

theorem slab_ae_Ico (hu : u ≠ 0) :
    slab u a b =ᵐ[Λ Plane] {q | |⟪u,q⟫| ∈ Set.Ico a b} := by
  filter_upwards [ae_abs_inner_ne hu a] with q hq
  change (a < |⟪u,q⟫| ∧ _) = (a ≤ |⟪u,q⟫| ∧ _)
  rw [lt_iff_le_and_ne, and_iff_left hq.symm]

theorem integrableOn_norm_slab (hu : u ≠ 0) (ha : 0 < a) :
    IntegrableOn (fun q => ‖q‖) (slab u a b) (Λ Plane) :=
  (Bose.slab_law hu).integrable_norm ha

theorem integrableOn_supp_slab (hu : u ≠ 0) (ha : 0 < a) (s : Finset Plane) :
    IntegrableOn (suppFun s) (slab u a b) (Λ Plane) :=
  (Bose.slab_law hu).integrable_supp ha s

theorem integral_slab_supp (hu : u ≠ 0) (ha : 0 < a) (hab : a ≤ b) (s : Finset Plane) :
    (∫ q in slab u a b, suppFun s q ∂Λ Plane) = Real.log (b/a) * meanWidth s :=
  (Bose.slab_law hu).width ha hab s

theorem integrableOn_inner_slab (hu : u ≠ 0) (ha : 0 < a) (v : Plane) :
    IntegrableOn (fun q => ⟪v,q⟫) (slab u a b) (Λ Plane) := by
  convert integrableOn_supp_slab hu ha {v} using 1
  ext q
  rw [suppFun_singleton, real_inner_comm]

open ProbabilityTheory in
theorem meanWidth_singleton_plane (v : Plane) : meanWidth {v} = 0 := by
  rw [meanWidth_eq]
  have h (q) : suppFun {v} q = ⟪v,q⟫ :=
    (suppFun_singleton v q).trans (real_inner_comm ..)
  simp_rw [h]
  rw [show (∫ q, ⟪v,q⟫ ∂stdGaussian Plane) = 0 from
    integral_strongDual_stdGaussian (innerSL ℝ v), mul_zero]

theorem integral_slab_inner (hu : u ≠ 0) (ha : 0 < a) (hab : a ≤ b) (v : Plane) :
    (∫ q in slab u a b, ⟪v,q⟫ ∂Λ Plane) = 0 := by
  have h (q) : suppFun {v} q = ⟪v,q⟫ :=
    (suppFun_singleton v q).trans (real_inner_comm ..)
  simpa only [h, meanWidth_singleton_plane,
    mul_zero] using integral_slab_supp hu ha hab {v}

theorem measure_slab_lt_top (hu : u ≠ 0) (ha : 0 < a) :
    Λ Plane (slab u a b) < ⊤ := by
  have hi : IntegrableOn (fun _ => a) (slab u a b) (Λ Plane) := by
    refine (integrableOn_inner_slab hu ha u).integrable.mono (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_slab] with q hq
    rw [Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
    exact hq.1.le
  rw [integrableOn_const_iff] at hi
  simpa [ha.ne'] using hi

theorem isFiniteMeasure_slab (hu : u ≠ 0) (ha : 0 < a) :
    IsFiniteMeasure ((Λ Plane).restrict (slab u a b)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_slab_lt_top hu ha⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
