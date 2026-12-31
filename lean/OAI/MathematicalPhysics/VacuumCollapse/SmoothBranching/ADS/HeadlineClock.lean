module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Bookkeeping for stages of the proof

The reference scale and the pair of target offset functions are common
to regular experiments and experiments witnessing visible collapse.
We give them their own names here so we can make assertions about them
separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

open Ultra

class ScaleClock where
  R : Hy Scale

class SweepTime where
  O : Hy Tangent.Offset

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
