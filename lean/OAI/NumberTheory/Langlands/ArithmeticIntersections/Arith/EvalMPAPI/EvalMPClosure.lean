module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalRestriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-! # EvalMPAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem EvalMPAPI.proved : EvalMPAPI := by
  have := EvalSimplex.proved
  exact {
    eval_mp := fun {_ _} m {_ _} h => (m.eval_restrict h).1
    eval_len := fun {_ _} m {_ _} h e => congrFun ((m.eval_restrict h).2 e)
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
