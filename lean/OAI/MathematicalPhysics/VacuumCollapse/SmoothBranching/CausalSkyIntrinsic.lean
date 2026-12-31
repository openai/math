module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI

/-!
# Detecting visibility intrinsically

In our setup, visibility (timelike signalling to ordinary null infinity)
can be detected entirely within the physical spacetime: look for
a future-complete null geodesic starting in the chronological future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

variable {N : Mfd 4}

def Lor.Seen (g : Lor N) (M : Set N) (x : N) : Prop :=
  ∃ p : Tangent N, g.Chron M x p.base ∧ g.IsCausal p ∧ p.vec ≠ 0 ∧
    g.normSq p = 0 ∧ Ici 0 ⊆ g.life M p

def Lor.IntrinsicVisibility (g h : Lor N) (M B : Set N) : Prop :=
  ∀ x ∈ M, h.Visible M B x ↔ g.Seen M x

namespace Sky

class IntrinsicAPI : Prop where
  intrinsic {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Paint g h M B P D → h.GH B → g.Exhausts M P D →
      g.IntrinsicVisibility h M B

namespace Paint
export IntrinsicAPI (intrinsic)
end Paint

end Sky

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
