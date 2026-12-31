module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicMake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicMake -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicStatic

-- internal

/-!
# Static checks for a DAC unit
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

theorem build : Usually (∀ r id : ℋ Addr,
    Build .dac r 0 {output id} depth (make r id)) := /-impl-/
  (ladder.and Blue.fitsGrating).mono fun ⟨_, _⟩ r id => Blue.UnitPlan.build ⟨r, id⟩

/-- One loop cut, besides bank cuts. -/
theorem only_cut : Usually (∀ r id : ℋ Addr, Ev (
    cut r ∈ (make r id).gives ∧
    ∀ s ∈ (make r id).gives, s.cut → s.zone ≠ .bank → s = cut r)) := /-impl-/
  (ladder.and Blue.fitsGrating).mono fun ⟨_, _⟩ r id => Blue.UnitPlan.only_cut ⟨r, id⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
