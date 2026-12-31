module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Stability
public import OAI.NumberTheory.Langlands.MotionSpectrum

import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.StabilityAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseCarriesAPI.PhaseCarriesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSetupAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunAPI.Run
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorphAPI.RunnerMorphAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.FocusAPI.ClosureFocusAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.BesselAPI.BesselAPI
import OAI.NumberTheory.Langlands.Base.BaseScalar

/-! Closure: stability in strong extensions. -/

open OAI.NumberTheory.Langlands.ArithmeticIntersections OAI.NumberTheory.Langlands.FundamentalCurve

attribute [local instance]
  Arith.Resolutions.proved
  Arith.RegularResolutionAPI.proved
  Arith.BasedLifts.proved
  Arith.BasedTestAPI.proved
  Arith.BasedUniqueAPI.proved
  heightAPI
  Jet.SetupAPI.proved
  OptimizationAPI.proved
  SetupPricesAPI.proof
  PhaseCarriesAPI.proved
  LevelSetupAPI.proof
  RunAPI.proved
  RunnerMorphAPI.proof
  RatesAPI.proof
  Arith.EvalMPAPI.proved
  Arith.LimitsAPI.proved
  Arith.DiagonalAPI.proved
  Arith.FormCompleteAPI.proved
  modesTheory
  FocusAPI.proof
  BesselAPI.proof

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Extension

open ED

public theorem StabilityAPI.proved [Division] [Division.Laws]
    [PencilExtension.{0}] [HaveMotionSpectrum] : StabilityAPI := by
  exact stabilityAPI (fun B _ => B.heightScalar_valid)

end OAI.NumberTheory.Langlands.FundamentalCurve.Extension
