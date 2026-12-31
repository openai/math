module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape

/-!
# A time-length for pilot selection
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

/-- Time for a return at the center, predicted by the regular station.
Measured in proper time of the physical metric, in units of AdS radius.
Before diagonalization. -/
class Seat [Request] [Design] [Block] where
  t : K
  t_pos : 0 < t
  t_price : Price 1 (t - K.real Real.pi)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
