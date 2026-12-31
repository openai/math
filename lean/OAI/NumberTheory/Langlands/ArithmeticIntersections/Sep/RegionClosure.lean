module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.DormantAPI.RegionAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Dormant
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssemblyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorClosure
import OAI.NumberTheory.Langlands.Ribbon.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.Close

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

public theorem dormantAPI [Serre.Available.{0}] [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] :
    DormantAPI := by
  have := Arith.GoodModelAPI.proved
  have := Arith.PlaceBridgeAPI.proved
  have := Arith.LimitsAPI.proved
  have := TensorFactorAPI.proved.{0}
  have := Ribbon.api
  have := LMS.dichotomyAPI.{0}
  have := Arith.EvalExtreme.proved
  exact dormant_of assemblyAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
