module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Closed.RepairClosed

/-!
# Width of the smooth collar

For the closed case, additional output of the repair, as in Al2.4.
It is the *same* repaired metric that has vacuum passage through the
entire horizon in chamber E (at finite high order), and a power lower
bound on the smooth width, valid up to and including the fold `p 0 = 0`.
We use the generator label at the corresponding time-angle (so at the
fold, angular position itself), and distance in `V 3`; any fixed smooth
sphere metric gives the same kind of bound. Constants and exponents can
depend on the launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

@[expose] public section

open Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

def RadWidth (G : Graph.Horizon) (rp : V 4 → Mat 4 4) : Prop :=
  ∃ (n : ℕ) (C : ℝ), 0 < C ∧ ∀ p : V 4, p 0 ≤ 0 → 0 ≤ G.gap p →
    G.gap p < C * dist (G.mark p) G.star ^ n →
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ rp q

class RadWidthA [Closed.Passage] : Prop where
  success : ∀ᶠ k in atTop, RadWidth (Closed.Passage.h k) (Closed.Passage.repaired k)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
