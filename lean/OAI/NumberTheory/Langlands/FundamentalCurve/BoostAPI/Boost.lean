module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentBoost

import OAI.NumberTheory.Langlands.FundamentalCurve.BoostAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.ClosureRunnerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixAPI.FlatMixProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlattenAPI.FlattenClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure

/-! Closure: BoostAPI. -/

open OAI.NumberTheory.Langlands.ArithmeticIntersections OAI.NumberTheory.Langlands.FundamentalCurve

attribute [local instance]
  Arith.LimitsAPI.proved
  Arith.ExistsECAPI.proved
  RunnerAPI.proof
  Arith.FlatMixAPI.of_flatten
  Arith.FlattenAPI.proved
  Arith.DiagonalAPI.proved
  Arith.FormCompleteAPI.proved

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem BoostAPI.proved :
    BoostAPI := by
  exact boostAPI

end OAI.NumberTheory.Langlands.FundamentalCurve
