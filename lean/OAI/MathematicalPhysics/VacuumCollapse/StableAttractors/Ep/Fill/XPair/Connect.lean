module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair.XExportDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion

-- internal

/-!
# Identification of installed exterior fields

Unfold the region-level descriptions (padding, actual field, host)
when working in the X construction; elsewhere they stay abstract.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair

set_option autoImplicit false

variable [Epoch] [Cur]

theorem pad_eq : macroX = pad := /-impl-/ by simp only [macroX]

theorem actual_eq : gX = actual := /-impl-/ by simp only [gX]

theorem host_eq (s : Cyl.Side) : s.region.host = host s := /-impl-/ by
  cases s <;> rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.XPair
