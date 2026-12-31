module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.DrawLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Force

/-!
# Reference cones for prepaying

Reflecting proof. Usability of the spliced cones for prepayment
(ADS G-end).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

variable [Tidy] [Draw]

class DrawEra : Prop where
  era {z p} : Vol z → DialTier p z →
    Pulse.Era (Shade.plan p) Dress.speed.ν (Draw.reg z) (Shade.front z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
