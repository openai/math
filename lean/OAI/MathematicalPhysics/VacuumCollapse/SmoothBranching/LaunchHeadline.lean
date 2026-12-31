module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev

/-!
# Quantifiers common to the main theorems

See Launch.Wide for the topology and Causal.Dev for the notion of maximal
development.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

/-- Predicate on development with marked initial surface. -/
abbrev DevPred := (N : Mfd 4) → Lor N → Set N → (V 3 → N) → Prop

/-- The data admit a maximal globally hyperbolic development satisfying a given predicate.
Developments are treated up to marked isometry. -/
def HasDev (conclusion : DevPred) (d : Data) : Prop :=
  ∃ (N : Mfd 4) (g : Lor N) (M : Set N) (σ : V 3 → N),
    g.MG M σ ∧ g.data σ = d ∧ conclusion N g M σ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
