module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Recognition

/-!
# Low test panel

ADS jbelt. The residual after Tanner correction will be priced
on these tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Soft Det

variable [Request] [Design] [Forecast] [Temper] [Zoom]

/-- Unit low test at a tone, for the Tanner discrepancy. -/
structure Panel (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) : Prop where
  eligible : Det.Eligible s (ear i) v
  low (a) : a ∉ LowMark s → v a = 0
  reality : i = 0 → conjR v = v
  sized : Sized s G (ear i) v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
