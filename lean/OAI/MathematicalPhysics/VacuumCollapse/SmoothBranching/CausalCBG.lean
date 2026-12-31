module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev

/-!
# Maximal development existence API

Choquet-Bruhat–Geroch for smooth data admitting a development, with
the regularity convention in `Causal.Dev`. Compare [V, §§A6.3–5].
See `MaximalAPI` for identifying a development as MG.

The `PastMax` condition packages inclusion of the entire MG past
when assembling a spacetime; it lets us do the identification
independently of proving past completeness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Set

namespace Cau

class CBG : Prop where
  exists_mg {M : Mfd 4} {g : Lor M} {U : Set M} {σ : V 3 → M} :
    g.Dev U σ →
    ∃ (N : Mfd 4) (g' : Lor N) (τ : V 3 → N), g'.MG univ τ ∧ g'.data τ = g.data σ

end Cau

namespace Lor

namespace DevAt
export Cau.CBG (exists_mg)
end DevAt

/-- The MG past is already included, in the sense of a (marking-preserving)
local isometry on an open set containing that past. -/
def PastMax {M : Mfd 4} (g : Lor M) (U : Set M) (σ : V 3 → M) : Prop :=
  ∃ (N : Mfd 4) (h : Lor N) (U' : Set N) (τ : V 3 → N) (W : Set N) (f : N → M),
    h.MG U' τ ∧ h.data τ = g.data σ ∧ h.past U' (range τ) ⊆ W ∧ W ⊆ U' ∧
    h.LocalIso g 1 W U f ∧ f ∘ τ = σ

end Lor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
