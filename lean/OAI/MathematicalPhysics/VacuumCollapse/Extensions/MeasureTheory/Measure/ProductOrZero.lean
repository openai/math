module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product bounds for arbitrary measures

The product used here agrees with Mathlib's product whenever the kernel
`x ↦ ν.map (Prod.mk x)` is a.e. measurable. Taking zero in the remaining
case preserves the unrestricted estimates in the Lean 4.32 release.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Extensions.MeasureTheory.Measure

set_option autoImplicit false

@[expose] public section
noncomputable section

open _root_.MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The product measure convention used in the bounds for arbitrary measures.
If the kernel is not even a.e. measurable, the release takes the product to
be zero. For an s-finite second factor this branch is never used. -/
def productOrZero (μ : Measure X) (ν : Measure Y) : Measure (X × Y) :=
  open Classical in
  if AEMeasurable (fun x ↦ ν.map (Prod.mk x)) μ then μ.prod ν else 0

lemma productOrZero_eq (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    productOrZero μ ν = μ.prod ν :=
  ite_eq_left Measurable.map_prodMk_left.aemeasurable

lemma quasiMeasurePreserving_fst_productOrZero (μ : Measure X) (ν : Measure Y) :
    Measure.QuasiMeasurePreserving Prod.fst (productOrZero μ ν) μ := by
  refine ⟨measurable_fst, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hμ
  rw [Measure.map_apply measurable_fst hs]
  unfold productOrZero
  split
  · rename_i h
    rw [Measure.prod, ← nonpos_iff_eq_zero]
    refine (Measure.bind_apply_le h (hs.preimage measurable_fst)).trans ?_
    rw [← lintegral_zero (μ := μ)]
    apply lintegral_mono_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with x hx
    rw [Measure.map_apply measurable_prodMk_left (hs.preimage measurable_fst)]
    have : Prod.mk x ⁻¹' Prod.fst ⁻¹' s = (∅ : Set Y) := by ext; simp [hx]
    simp [this]
  · simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Extensions.MeasureTheory.Measure
