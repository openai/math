module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantSupplyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantJournal

-- internal

/-!
# Plant disk theorem
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Oscillator matching, plots and Lipschitz estimates. -/
theorem supplyKit : Usually SupplyKit := /-impl-/
  powered.mono fun _ => PlantOps.supply

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
