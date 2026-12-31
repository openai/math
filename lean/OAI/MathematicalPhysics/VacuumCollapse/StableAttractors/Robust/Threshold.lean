module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Mend

-- internal

/-!
# An absolute finite threshold for the tube argument

The surgery energy theorem for stabilization jobs applies when the
cusp order is sufficiently high to afford tube cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

public noncomputable def required : Nat := /-impl-/
  ⌈100000000 / min StableAttractors.Robust.Train.mend.choose (0.01:ℝ)⌉₊

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
