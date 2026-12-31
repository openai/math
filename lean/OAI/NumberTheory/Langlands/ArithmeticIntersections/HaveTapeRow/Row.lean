module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RowProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem HaveTapeRow.proved : HaveTapeRow := by
  have := Arith.EvalRank.proved
  have := HaveTapeDepth.proved
  exact tapeRowProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections
