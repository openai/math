module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSeed

/-! The default zoom at the block scale. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra

variable [Request] [Design] [Block]

instance (priority := low) zoom : Zoom where
  eps := d
  pos := d_pos
  tiny := d_small

theorem zoom_eps [UIdx] : Zoom.eps = d := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
