module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Subtype measurable structure on `Circle`
-/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands

instance : MeasurableSpace Circle := by unfold Circle; infer_instance

instance : BorelSpace Circle :=
  inferInstanceAs (BorelSpace (Metric.sphere (0 : ℂ) 1))

end OAI.MeasureTheory.Langlands
