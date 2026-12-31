module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI

/-!
Variant locality estimate for a pane on input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

open Micro Ultra

class GalaxyExtraAPI : Prop where
  /-- A field localized to one pane is negligible at distant tiles,
  even upon applying a bounded deep operator. -/
  moot_tile_pane [Request] [Design] [Scene] [BrightSky]
    {I J} [Fintype I] [Fintype J] {T : Hy (COp I J)} {x : Hy (CField I)} {i j : HPane}
    (h : Deep T) (ht : OMB coarse 1 1 T 1) (hx : OBall coarse 1 x 1) (g : Distant i j) :
    Moot (tile j (T (pane i x)))

namespace Deep
export GalaxyExtraAPI (moot_tile_pane)
end Deep

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
