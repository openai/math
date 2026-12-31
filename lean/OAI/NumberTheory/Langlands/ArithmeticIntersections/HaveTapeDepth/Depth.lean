module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem HaveTapeDepth.proved : HaveTapeDepth := by
  have := Arith.EvalRank.proved
  exact tapeDepthProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections
