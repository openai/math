module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

/-!
# A line of the regular station (block version of the pump)

The stamped compact metric is in lab coordinates: time t, stereographic spatial
coordinates in the closed disk. It corresponds to the regular station, sampled
from zero phase at time zero.

Wall convention: time scaled by `1 + d0`; spatial coframe change with space-time
block `−ω × x`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section

open ZoomCalc

class Stamp [Request] [Design] [Block] where
  g : KV 4 → KMat 4 4
  d0 : K
  ω : KV 3

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
