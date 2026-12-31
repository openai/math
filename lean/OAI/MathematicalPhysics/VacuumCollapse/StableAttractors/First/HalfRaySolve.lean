module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfConstruction -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Params

/-!
# The high-frequency right solution

This file exposes the map; `Right` exposes the estimates.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

-- begin internal
-- Opacity guard also for kernel reduction.

private theorem witness : ∃ f : Trial → Met → Met →ₗ[ℝ] Met, f = @Parametrix.full :=
  ⟨_, rfl⟩

-- end internal

/-- Linear right solution to high accuracy for the local vacuum linearization.
Depends on background metric and trial. Linear also on arbitrary rough inputs
for convenience, using algebraic extension; estimates needed only for packets.
See [V] D1.4. -/
def raySolve [Trial] (g : Met) : Met →ₗ[ℝ] Met := /-impl-/
  Classical.choose witness inferInstance g

-- begin internal

private theorem raySolve_eq : @raySolve = @Parametrix.full :=
  Classical.choose_spec witness

-- end internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
