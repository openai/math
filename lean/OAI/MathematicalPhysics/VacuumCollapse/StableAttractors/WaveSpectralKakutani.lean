module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FPAux

-- internal

/-!
# Kakutani for locally convex spaces
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

/-- **Kakutani fixed point theorem**, locally convex version. -/
theorem kakutani_lcs {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {s : Set E} {F : E → Set E} (hne : s.Nonempty) (hc : IsCompact s) (hcv : Convex ℝ s)
    (hF : ∀ x ∈ s, (F x).Nonempty ∧ F x ⊆ s ∧ Convex ℝ (F x))
    (hgraph : IsClosed {p : E × E | p.1 ∈ s ∧ p.2 ∈ F p.1}) :
    ∃ x ∈ s, x ∈ F x := /-impl-/ by
  exact FPAux.kakutani_aux hne hc hcv hF hgraph

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
