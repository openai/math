module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TensorViaLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfileEdge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem SlopeTensor.proved (R : Arith) : SlopeTensor R := by
  apply of_pair
  let := EvalSimplex.proved
  intro _ e _ _
  exact e.tensor_len_slope

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
