module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Curtain
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Production
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ProvisionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeExact.Exact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.DanceFloorAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeAPI.ParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeLiftAPI.ParadeLiftAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalAPI.VerticalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.BesselAPI.BesselAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorphAPI.RunnerMorphAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.ClosureRunnerAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure

/-! # Fixed renewal -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped ED.Standard

public theorem fixedRenewal : FixedRenewal := by
  let := pencilExtension.{0}
  let := SetupPricesAPI.proof
  let := ProvisionAPI.proof
  let := RatesAPI.proof
  let := SlotsAPI.proved
  let := HaveTapeExact.proved
  let := HaveTapeDepth.proved
  let := Jet.SetupAPI.proved
  let := DanceFloorAPI.proof
  let := heightAPI
  let := PennantAPI.proof
  let := ParadeAPI.proof
  let := ParadeLiftAPI.proof
  let := TapeMap.PhaseAPI.proved
  let := EvalMPAPI.proved
  let := VerticalAPI.proof
  let := BesselAPI.proof
  let := FixedAPI.proof
  let := RunnerMorphAPI.proof
  let := RunnerAPI.proof
  let := RelAPI.proof
  let := FormCompleteAPI.proved
  let := LimitsAPI.proved
  let := DiagonalAPI.proved
  intro R _ Λ ec
  exact production ec

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
