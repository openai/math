module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Pointwise isotropic symbol estimates with smoothness

`K.Tame x σ c f` expresses the `K`-valuation bound with size
(loss exponent) `c` and cap `σ`, at the single point `x`.
For internal smooth fields on a domain and `σ ≥ 0`,
`View.Band 0 σ c` (unweighted) is this condition at every point.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual C∞ regularity at a point, with all fixed-order
`Sym` bounds at constant isotropic scale. -/
structure Tame (K : Scale) (x : ℋ E) (σ c : ℝ) (f : ℋ (E → F)) : Prop where
  smooth : Ev (CAt ⊤ f x)
  sym : K.g.Sym ⊤ f x (fun _ => K.val ^ σ) (K.val ^ c)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
