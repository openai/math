module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Contract
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicResult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicMakeCheck -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterSplitWorks -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Lattice

-- internal

/-!
# DAC solution

Proof of the payload contract for every installed DAC machine.

This module combines the hardware existence theorem with the construction in
`DAC.Lattice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac

set_option autoImplicit false

/-- Fulfillment of the payload contract. -/
public theorem solution :
    Usually (∀ r id : ℋ Addr, Installed (make r id) →
      Solution r id (token r id) (program r id)) := /-impl-/ by
  apply (ladder.and (Ep.splitGood.and (hardware.and (build.and only_cut)))).mono
  rintro _ ⟨_, _, hw, hb, hc⟩
  exact solution_of_exists (solutions hw hb hc)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac
