module

public import OAI.NumberTheory.Langlands.UnitDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

/-- A frequency measure with the bounds used in P2. In particular its support is
locally finite, and it is pure point. -/
structure FrequencyBound (Z : Measure ℝ) : Prop where
  growth : HasUnitBound Z (fun t => Real.log (2 + |t|))
  lower : ∀ t ∈ Z.support, 1 ≤ Z {t}

end OAI.NumberTheory.Langlands
