module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalLocalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalLocalAPI.LocalTurns

/-! Emitter tape closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

instance : ReversalLocalAPI := by
  have := Arith.EvalSimplex.proved
  exact ReversalLocalAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
