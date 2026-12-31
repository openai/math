module

public import OAI.NumberTheory.Langlands.ED.LocalAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.ConcentrationProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure

/-! # Renewal closure: Concentration -/

public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections

theorem Concentration.proof [Division] [Division.Laws] [PencilExtension.{0}] : Concentration := by
  let := Arith.DeviationAPI.proof
  exact Concentration.of_deviation

end OAI.NumberTheory.Langlands.ED
