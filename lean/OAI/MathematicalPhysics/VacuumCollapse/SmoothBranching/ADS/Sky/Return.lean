module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Terminal

/-!
# Reversing from launch

Outcome for any launch pulse (Cf. ADb). There is a new exterior,
still equal in an inner part and changed very little elsewhere.
Starting with that updated pulse we have evolution towards
an early slice which has charges exactly matching the reference
and is in the zone of agreement. Includes the final mark; as needed
at other wall cuts, up to pure time shift the warp is tiny.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

@[expose] public section

open Ultra Align ScaleClock
open scoped ContDiff

class ReturnAPI [Request] [Design] [Scene] [Arenas] [ScaleClock] : Prop where
  reversal (z : Hy Rep) (hz : Launch.Spark arena.seed arena.fill z) :
    ∃ (y : Hy Rep) (β : Hy (cyl → cyl)),
      Launch.EqualClose arena.seed y ∧ Layer.Adjusted (R.T + r0) β ∧
      Ev (∃ P : Piece, P.Ok ∞ ∧
        (∃ f, P.Bottom ∞ (Launch.port (overcoat y z)) f) ∧
        ∃ d, Direct.Terminal (P.W.reverse.remark β) P.K d ∧
          R.Exact d ∧ R.Zone Request.k d)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky
