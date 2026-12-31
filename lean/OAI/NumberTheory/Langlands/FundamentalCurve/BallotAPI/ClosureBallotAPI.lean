module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BallotAPI.RenewalBallotAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.SeatedProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProvisionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI.ExtendedDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.BookingAPI
import OAI.NumberTheory.Langlands.ED.Mix.HeightClosureFairAPI

/-! # Renewal closure: BallotAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open Voucher
open ED

public theorem BallotAPI.proof [Division] [Division.Laws] [PencilExtension.{0}] : BallotAPI := by
  let := DeviationAPI.proof
  let := EvalMPAPI.proved
  let := SetupPricesAPI.proof
  let := RatesAPI.proof
  let := RelAPI.proof
  let := ProvisionAPI.proof
  let := KernelAPI.proved
  let := Jet.SpecializationAPI.proved
  let := Jet.ExtendedDegreeAPI.proved
  let := BookingAPI.proof
  let := Mix.fairAPI
  exact BallotAPI.complete

end OAI.NumberTheory.Langlands.FundamentalCurve
