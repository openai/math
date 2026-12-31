module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Measure bind with the release's zero default -/

@[expose] public noncomputable section

open MeasureTheory

namespace OAI.MeasureTheory.Langlands

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Integrate a family of measures against `μ`. As in the release, the result
is zero if the family is not a.e. measurable. -/
def bindOrZero (μ : Measure X) (f : X → Measure Y) : Measure Y :=
  (mapOrZero f μ).join

theorem bindOrZero_eq_bind {μ : Measure X} {f : X → Measure Y} (hf : AEMeasurable f μ) :
    bindOrZero μ f = μ.bind f := by
  rw [bindOrZero, mapOrZero_eq_map hf, Measure.bind]

end OAI.MeasureTheory.Langlands

