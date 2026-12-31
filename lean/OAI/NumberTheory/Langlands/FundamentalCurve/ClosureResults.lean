module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalResults
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalResults.ResultsProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.DanceFloorAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.BesselAPI.BesselAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SaturationAPI.SaturationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeAPI.ParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeLiftAPI.ParadeLiftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.ClosureRunnerAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.VerticalAPI.VerticalAPI

/-! # Standard renewal package -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped ED.Standard

/-- Renewal results, including the Bessel inequality, in standard
division (`fc:ht:bessel`). -/
public theorem renewalResults : RenewalResults := by
  let := ED.pencilExtension.{0}
  let := heightAPI
  let := DanceFloorAPI.proof
  let := SetupPricesAPI.proof
  let := BesselAPI.proof
  let := FixedAPI.proof
  let := SaturationAPI.proof
  let := ParadeAPI.proof
  let := PennantAPI.proof
  let := ParadeLiftAPI.proof
  let := RunnerAPI.proof
  let := VerticalAPI.proof
  exact RenewalResults.of_api

end OAI.NumberTheory.Langlands.FundamentalCurve
