module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootChange
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieT

/-!
# Reversal fields: law of the untied field and its pair
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

open Ultra

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet]
  [Cargo] [Tow] [Null.Tie] [Action.Kit]

class TowOK : Prop where
  u [Voyage] [UIdx] [Aim] [hz : Horizon] : leg control = hz → rawU = Null.untie rawV
  x [Voyage] [UIdx] [Aim] : pairX = extractPair rawU

theorem TowOK.rawU_eq [TowOK] [Voyage] [Shot] [Span] [GoodShot] :
    Ev (rawU = Null.untie rawV) :=
  GoodShot.course.mono fun h => TowOK.u h.leg_eq

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
