module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Target
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Answer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

attribute [local instance]
  Arith.descentAPI
  Arith.LimitsAPI.proved
  Arith.DiagonalAPI.proved
  Arith.ChargeTensorAPI.proved
  Arith.HaveTiltTrick.proved

public theorem PenaltyAPI.proved : PenaltyAPI := by
  exact penaltyAPI_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
