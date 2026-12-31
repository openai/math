module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

attribute [local instance]
  Arith.descentAPI
  Arith.LimitsAPI.proved
  Arith.DiagonalAPI.proved
  Arith.ChargeTensorAPI.proved
  Arith.HaveTiltTrick.proved

public theorem wireAttainAPI : WireAttainAPI := by
  exact wireAttainAPI_of

public theorem clearAttainAPI : ClearAttainAPI := by
  have := wireAttainAPI
  exact clearAttainAPI_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
