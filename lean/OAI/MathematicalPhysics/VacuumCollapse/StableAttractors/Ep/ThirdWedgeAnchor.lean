module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Repair -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeSpool

/-!
# Witness at the station
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open ER

/-- Regular split witness at the station, both for `still.host` and `still.rem`.
Chosen periodic, temporal throughout the zone. Extend the host from the core:
in the zone below the lower barrier the cusp is silent anyway.
For usual Epochs, as in `Forward`. -/
def stillPart [Epoch] : ℋ TenF := /-impl-/
  Tail.extend (drum 100).core
    (Ep.station.g .inner ∘ Source.chart (fun t ↦ (Ep.station.frame t).1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
