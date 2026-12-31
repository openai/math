module

public import OAI.NumberTheory.Langlands.Floor
import OAI.NumberTheory.Langlands.FundamentalCurve.DanceFloorAPI.FloorProof
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-! # Renewal closure: DanceFloorAPI -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem DanceFloorAPI.proof : DanceFloorAPI := by
  let := SetupPricesAPI.proof
  let := OptimizationAPI.proved
  let := Jet.SetupAPI.proved
  let := ReflectionAPI.proved
  let := Resolutions.proved
  let := RegularResolutionAPI.proved
  let := BasedLifts.proved
  let := BasedTestAPI.proved
  let := BasedUniqueAPI.proved
  exact DanceFloorAPI.of_optimizer

end OAI.NumberTheory.Langlands.FundamentalCurve
