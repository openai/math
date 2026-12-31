module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit

/-!
# Finite profile control support for station
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open Source (Config)

variable {c : Config}

/-- The ordinary seam grid is available using profiles in the given box. -/
def Catch (s : Station c) (B : Set (X 3)) : Prop :=
  ∃ (n : ℕ) (g : Aug.Grid c n), g.Works s.orbit ∧ ∀ z, tsupport (g.knob z) ⊆ B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
