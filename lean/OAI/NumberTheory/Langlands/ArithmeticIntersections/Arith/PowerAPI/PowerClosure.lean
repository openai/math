module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PowerProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.Transverse.Closure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem PowerAPI.proved : PowerAPI := by
  exact @power_of_echo NeutralEchoAPI.proved Transverse.approxAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
