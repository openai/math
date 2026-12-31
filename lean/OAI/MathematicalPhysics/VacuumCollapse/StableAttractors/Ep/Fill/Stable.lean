module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod

/-! # Regularity for fixture fields -/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

variable [Epoch]

/-- Uniform smooth bounds, torus-periodic. -/
structure Stable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 4 → E)) : Prop where
  smooth : Ev (COn ⊤ f Set.univ)
  periodic : Ev (PerX Δ f)
  low (x : ℋ (X 4)) : ordinary.Sym ⊤ f x 1 1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
