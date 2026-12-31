module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightCylinderAPI
import OAI.NumberTheory.Langlands.ED.Mix.CylinderProof
import OAI.NumberTheory.Langlands.ED.Mix.SceneProof
import OAI.NumberTheory.Langlands.ED.Mix.Sprout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotMoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.MixAPI.Closure

/-!
# Cylinder API closure
-/

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith

public theorem cylinderAPI : CylinderAPI := by
  have := Resolutions.proved
  have := BasedTestAPI.proved
  have := BasedUniqueAPI.proved
  have := BasedLifts.proved
  have := OptimizationAPI.proved
  have := SlotMoverAPI.proved
  have := SetupPricesAPI.proof
  have := Jet.SetupAPI.proved
  have := Jet.GenericAPI.proved
  have := Jet.Low.MixAPI.proved
  have := sprout
  have := sceneProof
  exact ofScene

end OAI.NumberTheory.Langlands.ED.Mix
