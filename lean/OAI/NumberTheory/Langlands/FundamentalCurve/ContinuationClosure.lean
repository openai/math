module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplitAPI.LevelSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContinuationCoverAPI.ContinuationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ContinuationAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttainClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelAttainmentAPI.LevelAttainmentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

attribute [local instance]
  Arith.LimitsAPI.proved
  Arith.DiagonalAPI.proved
  Arith.ChargeTensorAPI.proved
  Arith.HaveTiltTrick.proved
  Arith.wireAttainAPI
  Arith.clearSplitAPI
  BaseDescentAPI.proved
  SingleLevelActionAPI.proved
  LevelAttainmentAPI.proved
  scalarLevelAPI

public theorem ContinuationCoverAPI.proved : ContinuationCoverAPI := by
  exact ContinuationCoverAPI.of

public theorem LevelSplitAPI.proved : LevelSplitAPI := by
  exact LevelSplitAPI.of

end OAI.NumberTheory.Langlands.FundamentalCurve
