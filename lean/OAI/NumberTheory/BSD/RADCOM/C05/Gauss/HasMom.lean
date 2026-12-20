module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Defs

/-!
# Random variables with all moments

A property pairing well with `Pleasant`. Used for the grid volume law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
open MeasureTheory

/-- All moments finite; strongly measurable. -/
@[fun_prop]
structure HasMom {X E : Type*} [MeasurableSpace X]
    [PseudoMetricSpace E] [Zero E] (μ : Measure X) (f : X → E) : Prop where
  stronglyMeasurable : StronglyMeasurable f
  moments (n : ℕ) : Integrable (fun x ↦ (1 + dist (f x) 0) ^ n) μ

end OAI.NumberTheory.BSD.RADCOM.Gauss
