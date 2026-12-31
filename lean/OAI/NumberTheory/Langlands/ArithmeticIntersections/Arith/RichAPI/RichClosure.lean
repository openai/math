module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EndProof
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalSquareAPI.SquareClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECRetAPI.ECRetClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitRetAPI.LimitRetClosure

/-! # Closure: RichAPI -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem RichAPI.proved : RichAPI := by
  exact @richProof OC.pathAPI PlaceBridgeAPI.proved separationTransport
    DiagonalSquareAPI.proved LimitsAPI.proved DiagonalAPI.proved
    Transverse.BaseStrongAPI.proved NeutralEchoAPI.proved ECRetAPI.proved LimitRetAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
