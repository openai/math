module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralDiagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

/-!
# Closure: NeutralEchoAPI
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem NeutralEchoAPI.proved : NeutralEchoAPI := by
  exact @neutralEchoAPI_of_limits LimitsAPI.proved DiagonalAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
