module

public import OAI.NumberTheory.Langlands.SpCylAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-!
# Tangent and mixed cylinders (closure)
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem SpCylAPI.proved : SpCylAPI := by
  exact @SpCylAPI.of_eval SlopeTensor.proved EvalRank.proved

public theorem TangentAPI.proved : TangentAPI := SpCylAPI.proved.toTangentAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
