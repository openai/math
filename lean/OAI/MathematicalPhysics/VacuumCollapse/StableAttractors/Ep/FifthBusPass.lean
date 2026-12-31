module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthCircuitInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Static -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusLayout -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr

-- internal

/-!
# Static validity of the bus hardware

For layout assembly.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- The layout package meets its building specification and its
memory cuts come with guards (for Far filters). -/
theorem bus_pass : Usually (BusPass busLayout) := /-impl-/
  Fifth.Bus.Static.hardware_pass

/-- Exact identification of detector addresses in this package. -/
theorem bus_marks : Usually <| Ev (∀ a : Addr,
    (∃ g ∈ busLayout, g.addr = a ∧ g.detect) ↔ a ∈ Set.range detAddr) := /-impl-/
  Fifth.Bus.Static.marks

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
