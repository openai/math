module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundrySensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy

/-!
# Room for sensors
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl

/-- Closed periodic patch strictly containing sensor supports. Also for
interior actuators except scale actuators. Clearance from regular flight
segments in the working region, using an elementary test rather than
referring to individual rays. -/
structure Station.SafePatch {c : Source.Config} (S : Station c) (d : Passage.Design)
    (f : ER.TenF) (P : Set (X 4)) : Prop where
  closed : IsClosed P
  periodic : Periodic (fun x => x ∈ P) S.L
  inside : ∀ x ∈ P, 0 < rad x ∧ gap (S.H .inner) x < 0 ∧ x ≠ S.orbit.ray (x 0)
  away : ∃ r > 0, ∀ x ∈ P, ∀ y, S.Shallow d y → Passage.Near S.zoom d y → r ≤ dist x y
  sensor : tsupport f ⊆ interior P
  channels : ∃ r > 0, (S.par .inner).Channels ⊤ (interior P) r

namespace Ep

/-- Interior sensor patch over the whole time axis. -/
def readPatch [Epoch] : Set (X 4) :=
  Classical.epsilon (flatStation.SafePatch design ampSensor)

theorem early_readPatch : Early 40000001 readPatch :=
  (((early_flatStation.map (fun S d f => Classical.epsilon (S.2.SafePatch d f))).ap
    early_design).ap early_ampSensor)

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
