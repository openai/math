module

public import OAI.NumberTheory.Langlands.Tensor.BasicAdelic

/-!
# Joint prices input for the cost comparison
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open MeasureTheory Tensor

/-- A geometric price and a law of finite-place prices at the indicated scale,
with domination and unscored gap budget. -/
structure Joint {F : Type} [Field F] [NumberField F]
    (G : Price ℂ F) (μ : ProbabilityMeasure (Price ℂ F))
    (v : FinPlace F) (c : ℝ) (hc : 0 < c) : Prop where
  geolaw : G.MetricLaw .trivial
  support : Price.LawCompares μ G (.id F) (v.toPlace.tariffAt c hc)
  budget : G.Budget (fun _ : Unit ↦ v.toPlace) (fun _ ↦ .id F)
    (fun _ ↦ v.toPlace.tariffAt c hc) (fun _ ↦ μ)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
