module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttainClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.SeedClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

attribute [local instance]
  Arith.LimitsAPI.proved
  Arith.DiagonalAPI.proved
  Arith.ChargeTensorAPI.proved
  Arith.HaveTiltTrick.proved
  Arith.wireAttainAPI
  Arith.HullAPI.proved
  Elim.seedAPI

public theorem clearSplitAPI : ClearSplitAPI := by
  exact clearSplitAPI_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
