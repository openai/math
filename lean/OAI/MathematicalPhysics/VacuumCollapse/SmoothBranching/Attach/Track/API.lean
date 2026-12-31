module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.RollSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs

/-!
# Horizon tracking through attachment

At the exact station splice, even after leaving the degenerate station,
we need to carry a horizon along. Here is the outer interface for that
tracking result (cf. Ak3).

Given path and reel as in the attachment setup, on the smooth-horizon
side, we can arrange a sufficiently slow pacing condition such that,
after spooling, we obtain an actual regular horizon, with the right
vessel (including vacuum up to it with some room) and even a return of
the horizon to the anchoring model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track

set_option autoImplicit false

@[expose] public section

open Set Filter Cyl

class API [Target] [Setup] [Lyric] [ECore] : Prop where
  round : ∃ pace : ℝ → ℝ, (∀ x ∈ Ioc 0 1, 0 < pace x) ∧
    ∀ R : Reel, R.Unspools pace → ∃ H,
      (∀ᶠ j in atTop, (R.vessel H j).Ready) ∧
      SendsH (R.vessel H) (Geometry.edge (ge Setup.anchor.g) World.rim World.stop).radGraph

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track
