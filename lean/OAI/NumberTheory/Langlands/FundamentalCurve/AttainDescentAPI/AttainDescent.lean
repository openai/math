module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentBoost
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension

import OAI.NumberTheory.Langlands.FundamentalCurve.Alignment.DescentAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseCarriesAPI.PhaseCarriesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorphAPI.RunnerMorphAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal

/-! Closure: AttainDescentAPI. -/

open OAI.NumberTheory.Langlands.ArithmeticIntersections OAI.NumberTheory.Langlands.FundamentalCurve

attribute [local instance]
  IntervalAPI.proved
  SetupPricesAPI.proof
  Arith.EvalMPAPI.proved
  heightAPI
  Arith.ResolutionAPI.proved_false
  Arith.BasedTestAPI.proved
  Arith.BasedLifts.proved
  Arith.BasedUniqueAPI.proved
  PhaseCarriesAPI.proved
  Jet.SetupAPI.proved
  OptimizationAPI.proved
  RunnerMorphAPI.proof
  Arith.HullAPI.proved

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED

public theorem AttainDescentAPI.proved
    [Division] [Division.Laws] [PencilExtension.{0}] :
    AttainDescentAPI := by
  exact Alignment.attainDescent

end OAI.NumberTheory.Langlands.FundamentalCurve
