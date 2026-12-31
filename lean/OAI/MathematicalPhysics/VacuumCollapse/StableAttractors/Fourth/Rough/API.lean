module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Low -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Airfare -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Target

/-!
# Corridor estimate (ERough)

Retarded problem in one optical chart. See `Target` and `Core` for
definitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough

set_option autoImplicit false

noncomputable section

private theorem complete : ∃ N ps alg, 0 < N ∧ Goal N ps alg := /-impl-/
  assemble low

public section

/-- Universal loss (derivative budget, polynomial slope, also
required time-length and accuracy budgets). -/
def budget : ℕ := /-impl-/ complete.choose

/-- Universal low-bound probe list. -/
def probes : List Probe := /-impl-/ complete.choose_spec.choose

/-- Single corridor retarded solution operator. -/
def solve : Algorithm := /-impl-/ complete.choose_spec.choose_spec.choose

theorem budget_pos : 0 < budget := /-impl-/ complete.choose_spec.choose_spec.choose_spec.1

/-- Corridor estimate. -/
theorem estimate : Goal budget probes solve := /-impl-/
  complete.choose_spec.choose_spec.choose_spec.2

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough
