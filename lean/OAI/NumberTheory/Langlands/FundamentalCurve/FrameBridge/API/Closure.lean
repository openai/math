module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridgeSplit
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SeatedAPI.SeatedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.AtSlotAPI.AtSlotAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeAPI.ParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeLiftAPI.ParadeLiftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.DanceFloorAPI
import OAI.NumberTheory.Langlands.ED.Concentration
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureMixFrameAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PaddingAPI.PaddingProof
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Trail
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Embark
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Nest

/-!
# Frame Bridge closure

Paper 2, attainment argument.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec

theorem API.proved
    [Division] [Division.Laws] [PencilExtension.{0}]
    [AttainDescentAPI] [BoostAPI] [ClearSplitAPI]
    [FrameAPI] [Calibration] :
    API := by
  let := DeviationAPI.proof
  let := RelAPI.proof
  let := SeatedAPI.proof
  let := AtSlotAPI.proof
  let := ParadeAPI.proof
  let := ParadeLiftAPI.proof
  let := SetupPricesAPI.proof
  let := RatesAPI.proof
  let := DanceFloorAPI.proof
  let := Concentration.proof
  let := Mix.frameAPI
  let := heightAPI
  let := EvalMPAPI.proved
  let := Jet.SetupAPI.proved
  let := SlotsAPI.proved
  let := Spec.slotAPI
  let := PaddingAPI.of_frame
  let := Charter.of_slots
  exact Charter.exact.interior.api

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
