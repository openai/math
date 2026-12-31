module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsScore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsNeedle

/-!
# Calibration of leak score and terminal reading
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

open Ultra
open scoped FastInstances FastInstances.Normed

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Tow] [Bench]

class MeterID [Leak.Meter] : Prop where
  eq [Voyage] [Shot] [Span] [GoodShot] : Ev (leakScore = Leak.score pairX)

class NeedleID [Soft.Needle] : Prop where
  eq [Voyage] [Shot] [Span] [GoodShot] :
    Ev (reading = (m / M)⁻¹ • Soft.dialRead tT (wavePart pairX))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
