module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointForecast
import OAI.NumberTheory.Langlands.FundamentalCurve.Weather
import OAI.NumberTheory.Langlands.FundamentalCurve.CampBudget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI.ExtendedDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof

/-! Closure module for `Forecast`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem Forecast.proved : Forecast := by
  let := Resolutions.proved
  let := BasedLifts.proved
  exact @forecast KernelAPI.proved OptimizationAPI.proved Jet.ExtendedDegreeAPI.proved SlotJetAPI.proved
    (Resolutions.api _) RegularResolutionAPI.proved BasedTestAPI.proved (BasedLifts.api _)
    CampBudget.proved IntervalAPI.proved TotalKit.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
