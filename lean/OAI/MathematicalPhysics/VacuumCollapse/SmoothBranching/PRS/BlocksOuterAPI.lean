module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outer.Aligned
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Twin

/-!
# Outer caps

Effective two-vertex plan for PRS. Input: aligned strips and the
stationary box at the end of the path (i.e., the high-regularity
sphere realized late in those strips).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

open DeckStat Filter Set

class OuterAPI : Prop where
  make {k n : ℕ} {S : Box} :
    2*k + 200 ≤ n → S.High n → S.p.Live → Outer.Moves n S.p →
      ∀ᶠ B in atTop, ∃ P : Plan, P.TwinReady k univ (Cyl.met S.g) (S.B ^ 2) ∧ P.B = B

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
