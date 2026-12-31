module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bower.Bessel
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Bower.Overstory
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.StabilityAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.BallotAPI.ClosureBallotAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ProvisionAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.StageAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure

/-! # Bessel in ambient and reduced arithmetics -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bower

open ArithmeticIntersections Arith ED
open scoped ED.Standard

public theorem ambientBessel : AmbientBessel := by
  let := pencilExtension.{0}
  let := LimitsAPI.proved
  let := DiagonalAPI.proved
  let := FormCompleteAPI.proved
  let := LimitSpecAPI.proved
  let := FormTorsionCompleteAPI.proved
  let := TapeMap.PhaseAPI.proved
  let := BasedLifts.proved
  let := BasedTestAPI.proved
  let := BasedUniqueAPI.proved
  let := RelAPI.proof
  let := BallotAPI.proof
  let := DeviationAPI.proof
  let := heightAPI
  let := ProvisionAPI.proof
  let := Renewal.StageAPI.proof
  let := SetupPricesAPI.proof
  let := EvalMPAPI.proved
  let := RatesAPI.proof
  let := Resolutions.proved
  let := HaveTapeSource.proved
  let := OptimizationAPI.proved
  let := RegularResolutionAPI.proved
  let := TapeMap.CoreMapAPI.proved
  intro G _ _ _ _ _ L R P t _ l m s h hs
  have fair : Fair l m := ⟨h,inferInstance⟩
  exact overstory h hs (Extension.valid_model fair.provision.regular)

public theorem reducedBessel : ReducedBessel := by
  let := SetupPricesAPI.proof
  intro G _ _ _ _ _ L R P t _ _ l m s h hs
  let := h.prices.ambient
  exact ambientBessel h hs

end OAI.NumberTheory.Langlands.FundamentalCurve.Bower
