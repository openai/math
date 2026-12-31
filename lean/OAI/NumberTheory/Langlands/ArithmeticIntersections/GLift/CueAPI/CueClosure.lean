module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CueProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

public theorem CueAPI.proved : CueAPI := by
  let := Arith.EvalRank.proved
  exact cueAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
