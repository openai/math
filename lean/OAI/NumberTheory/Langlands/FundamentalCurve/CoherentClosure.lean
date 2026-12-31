module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Steps

import OAI.NumberTheory.Langlands.FundamentalCurve.CoherentProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAxes.AtlasAxes
import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveWindowCore.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowClosureAxisUnary

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveSeries.proved : HaveSeries := by
  let := Arith.BasedLifts.proved
  exact @HaveSeries.make ActiveWindowCore.proved HaveVertical.proved
    Arith.BasedUniqueAPI.proved inferInstance Arith.BasedTestAPI.proved

public theorem AJ.StepDate.proved : AJ.StepDate := by
  exact AJ.stepDate_of AtlasAxes.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
