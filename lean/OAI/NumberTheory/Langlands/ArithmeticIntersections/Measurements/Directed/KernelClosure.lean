module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Plus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.TablesTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.KernelTheorem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Recovery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Curve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.QuantCurve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairDissociation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeClosure
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import OAI.NumberTheory.Langlands.Tensor.Contract
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureClosure
import OAI.Combinatorics.Langlands.Crossing.Transfer
import OAI.Combinatorics.Langlands.Crossing.Packing

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Combinatorics.Langlands

open Pricing Curvature

theorem kernelPlusAPI : KernelPlusAPI := by
  have := envelopeAPI
  have := Tensor.widthAPI
  have := tables Crossing.oPlanResult Crossing.twoOrders
  apply mkKernelPlusAPI rowPriceTheorem stablePriceTheorem
  · have := Tensor.curvatureAPI
    exact ⟨curveTheorem, curvedTheorem, starTheorem, recovery⟩
  · intro _ _ h
    exact ⟨h.toWeakLaw.pi, h.toWeakLaw.coeff_cost rfl⟩

theorem kernelAPI : KernelAPI := by
  exact kernelPlusAPI.basic

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
