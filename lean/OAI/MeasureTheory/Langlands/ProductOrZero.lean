module

public import OAI.MeasureTheory.Langlands.BindOrZero
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product measure with zero default

Mathlib forms a product by integrating the section measures `x ↦ ν.map (Prod.mk x)`.
The release gave zero when this family was not a.e. measurable. The old and new
products agree whenever the second measure is s-finite.
-/

@[expose] public noncomputable section

open Filter MeasureTheory

namespace OAI.MeasureTheory.Langlands

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- The release's product measure, including the case where `ν` is not s-finite. -/
def prodOrZero (μ : Measure X) (ν : Measure Y) : Measure (X × Y) :=
  bindOrZero μ (fun x ↦ ν.map (Prod.mk x))

lemma prodOrZero_eq_prod [SFinite ν] : prodOrZero μ ν = μ.prod ν := by
  rw [prodOrZero, bindOrZero_eq_bind Measurable.map_prodMk_left.aemeasurable, Measure.prod]

/-- The direction of the a.e. section theorem used for arbitrary measures. -/
lemma ae_prodOrZero {p : X × Y → Prop} (hp : MeasurableSet {z | p z})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p (x, y)) : ∀ᵐ z ∂prodOrZero μ ν, p z := by
  have hs : MeasurableSet {z | ¬p z} := hp.compl
  rw [prodOrZero, bindOrZero]
  by_cases hm : AEMeasurable (fun x ↦ ν.map (Prod.mk x)) μ
  · rw [ae_iff, mapOrZero_eq_map hm, ← Measure.bind, Measure.bind_apply hs hm]
    refine (lintegral_congr_ae ?_).trans lintegral_zero_fun
    filter_upwards [h] with x hx
    rw [Measure.map_apply measurable_prodMk_left hs]
    exact ae_iff.mp hx
  · simp [mapOrZero_eq_zero hm]

end OAI.MeasureTheory.Langlands
