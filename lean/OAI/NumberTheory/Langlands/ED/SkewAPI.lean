module

public import OAI.NumberTheory.Langlands.ED.LocalAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.SkewProof
import OAI.NumberTheory.Langlands.ED.AnomalyProof

/-! # Renewal closure: SkewAPI -/

public section

namespace OAI.NumberTheory.Langlands.ED

theorem SkewAPI.proof [Division] [Division.Laws] [PencilExtension.{0}] : SkewAPI := by
  let := anomalyAPI
  exact SkewAPI.of_anomaly

end OAI.NumberTheory.Langlands.ED
