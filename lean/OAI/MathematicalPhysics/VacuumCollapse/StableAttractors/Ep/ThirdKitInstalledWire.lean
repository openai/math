module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitPreliminary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Workshop

-- internal

/-!
# Nominal wire assignment

Final polygon and knob selection (bodies not exposed). See Chosen for
validity and Spacing for geometry and separation.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Transmit

/-- Final wire polygon. -/
def poly [Epoch] : ℋ (Port → Polygon) := /-impl-/
  Kit.Shop.jig Kit.Shop.roll

/-- Final ruling choices. -/
def seed [Epoch] : ℋ (Port → Seed) := /-impl-/
  Kit.Shop.swivel Kit.Shop.roll

/-- Restored wire in nominal geometry (sending epoch 0). -/
@[expose] def wire [Epoch] : ℋ (Port → Wire) :=
  fun p => restore p (poly p) (seed p)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
