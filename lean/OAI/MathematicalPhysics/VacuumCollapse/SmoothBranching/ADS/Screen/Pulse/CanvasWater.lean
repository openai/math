module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice

/-! # Scales for the radial pencil -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block]

/-- The pulse width: δ in `qpre`. -/
def pitch : K := mon ((s 800 : ℝ) - s 470)

/-- Buffer radius in body units. -/
def burner : K := mon (-(s 430 : ℝ))

theorem pitch_pos : 0 < pitch := mon_pos _
theorem burner_pos : 0 < burner := mon_pos _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
