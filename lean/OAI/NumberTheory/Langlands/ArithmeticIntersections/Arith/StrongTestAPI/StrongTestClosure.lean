module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongTestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltSeqClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WalkMap

/-! # StrongTestAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem StrongTestAPI.proved : StrongTestAPI := by
  have := HaveStepSeq.proved
  exact .of_step

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
