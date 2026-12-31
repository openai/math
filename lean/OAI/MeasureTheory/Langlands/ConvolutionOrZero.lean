module

public import OAI.MeasureTheory.Langlands.ProductOrZero
public import Mathlib.MeasureTheory.Group.Convolution

/-! # Additive convolution with the release's measure conventions -/

@[expose] public noncomputable section

open MeasureTheory

namespace OAI.MeasureTheory.Langlands

variable {G : Type*} [AddMonoid G] [MeasurableSpace G]

/-- The release used the zero default both to form the product measure and
to take its image under addition. -/
def convOrZero (μ ν : Measure G) : Measure G :=
  mapOrZero (fun p ↦ p.1 + p.2) (prodOrZero μ ν)

theorem convOrZero_eq_conv [MeasurableAdd₂ G] {ν : Measure G} [SFinite ν] (μ : Measure G) :
    convOrZero μ ν = μ.conv ν := by
  rw [convOrZero, prodOrZero_eq_prod, mapOrZero_eq_map measurable_add.aemeasurable, Measure.conv]

end OAI.MeasureTheory.Langlands

