module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# The top slow rate for coupled inversions on the interior wedge
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch]

def σSolver := Epoch.tiny 65_000_000
/-- Derivative rate cap in `Spool`; still very slow in H, but above the rate `RI` used
for the construction of the uncut metric itself. -/
def RSolver : ℋ ℝ := H.val ^ σSolver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
