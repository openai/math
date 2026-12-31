module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FPAux

-- internal

/-!
# Topological fixed-point theorems
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- **Schauder fixed point theorem**. -/
theorem schauder {f : E → E} (hne : s.Nonempty) (hcl : IsClosed s) (hcv : Convex ℝ s)
    (hmap : Set.MapsTo f s s) (hf : ContinuousOn f s)
    (hc : IsCompact (closure (f '' s))) : ∃ x ∈ s, f x = x := /-impl-/ by
  exact FPAux.schauder_aux hne hcl hcv hmap hf hc

/-- Compact convex version (includes Brouwer's theorem). -/
theorem fixedPoint {f : E → E} (hne : s.Nonempty) (hc : IsCompact s) (hcv : Convex ℝ s)
    (hmap : Set.MapsTo f s s) (hf : ContinuousOn f s) : ∃ x ∈ s, f x = x := /-impl-/ by
  apply schauder hne hc.isClosed hcv hmap hf
  have him := hc.image_of_continuousOn hf
  rwa [him.isClosed.closure_eq]

/-- **Kakutani fixed point theorem**. -/
theorem kakutani {F : E → Set E} (hne : s.Nonempty) (hc : IsCompact s) (hcv : Convex ℝ s)
    (hF : ∀ x ∈ s, (F x).Nonempty ∧ F x ⊆ s ∧ Convex ℝ (F x))
    (hgraph : IsClosed {p : E × E | p.1 ∈ s ∧ p.2 ∈ F p.1}) :
    ∃ x ∈ s, x ∈ F x := /-impl-/ by
  exact FPAux.kakutani_aux hne hc hcv hF hgraph

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
