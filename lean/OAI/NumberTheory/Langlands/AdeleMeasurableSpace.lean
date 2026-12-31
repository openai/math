module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.NumberTheory.Langlands.RestrictedProduct.Borel
public import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable

/-!
# Measurable structures
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Field K] [NumberField K]

noncomputable instance : MeasurableSpace (IdeleClass K) := by unfold IdeleClass; infer_instance

instance : SecondCountableTopology (IdeleClass K) :=
  (inferInstance : SecondCountableTopology (Idele K ⧸ (Idele.principal K).range))

end OAI.NumberTheory.Langlands
