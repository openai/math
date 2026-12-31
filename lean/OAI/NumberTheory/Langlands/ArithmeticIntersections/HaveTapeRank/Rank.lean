module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem HaveTapeRank.proved : HaveTapeRank := by
  have := HaveTapeDepth.proved
  have := Arith.EvalRank.proved
  exact tapeRankProof

end OAI.NumberTheory.Langlands.ArithmeticIntersections
