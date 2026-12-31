module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure

/-!
# Closure: LargeBatteryAPI
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem LargeBatteryAPI.proved : LargeBatteryAPI := by
  exact @largeBatteryAPI_of_limits LimitsAPI.proved DiagonalAPI.proved ECRetAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
