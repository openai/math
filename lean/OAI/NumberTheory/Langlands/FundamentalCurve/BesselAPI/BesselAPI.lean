module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalBesselAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Endgame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DanceFloorAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.ClosureRunnerAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalAPI.VerticalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.StageAPI

/-! # Renewal closure: BesselAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

open ED

theorem BesselAPI.proof [Division] [Division.Laws] [PencilExtension.{0}] : BesselAPI := by
  let := Arith.LimitsAPI.proved
  let := Arith.DiagonalAPI.proved
  let := Arith.RelAPI.proof
  let := Arith.DeviationAPI.proof
  let := DanceFloorAPI.proof
  let := heightAPI
  let := SetupPricesAPI.proof
  let := RunnerAPI.proof
  let := VerticalAPI.proof
  let := Arith.FormCompleteAPI.proved
  let := Renewal.StageAPI.proof
  exact BesselAPI.of_renewal

end OAI.NumberTheory.Langlands.FundamentalCurve
