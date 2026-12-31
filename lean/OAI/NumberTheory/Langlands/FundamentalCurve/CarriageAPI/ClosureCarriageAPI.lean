module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CarriageAPI.RenewalCarriageAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.CarriageAPI.Carriage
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

/-! # Renewal closure: CarriageAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open Voucher

public theorem CarriageAPI.proof : CarriageAPI := by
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
  exact CarriageAPI.complete

end OAI.NumberTheory.Langlands.FundamentalCurve
