module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Anchor

/-!
# Flagship anchoring
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section

open Ultra Align Years

/-- The original reference launches have pieces of solution to them, anchored
as desired at the cap. -/
class FlotillaAnchor [Request] [Design] [Scene] [Arenas] [Dial] [Launch.Flotilla] : Prop where
  arcs : Ev (∀ p : Dial.V, ‖p‖ ≤ 1 → Sky.Arcs Arenas.δ arena.cap (Launch.flagshipZ p))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
