module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Vertical
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.VerticalProof
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeExact.Exact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProvisionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI.ExtendedDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.BookingAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureFairAPI

/-! # Vertical renewal -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped ED.Standard

public theorem verticalRenewal : VerticalRenewal := by
  let := pencilExtension.{0}
  let := Jet.SetupAPI.proved
  let := SetupPricesAPI.proof
  let := HaveTapeExact.proved
  let := HaveTapeDepth.proved
  let := RatesAPI.proof
  let := FormCompleteAPI.proved
  let := FormTorsionCompleteAPI.proved
  let := TapeMap.PhaseAPI.proved
  let := LimitSpecAPI.proved
  let := EvalMPAPI.proved
  let := LimitsAPI.proved
  let := DiagonalAPI.proved
  let := ProvisionAPI.proof
  let := KernelAPI.proved
  let := Jet.SpecializationAPI.proved
  let := SlotsAPI.proved
  let := Jet.ExtendedDegreeAPI.proved
  let := RelAPI.proof
  let := Voucher.BookingAPI.proof
  let := DeviationAPI.proof
  let := Mix.fairAPI
  intro G _ _ _ _ _ L I U R P t _ l m s _ h hs
  exact vertical h hs

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
