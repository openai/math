module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochUsually
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.SecondFoundryInstallable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Remote -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PostOffice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondMarkerDetect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondStocked

-- internal

/-!
# Discharging the epoch condition

We can schedule the interior installation. Assemble a flat site
on a modified station, then arrange all the releases via remote
correction; also arrange the gate supply at the flat station.
This uses only scheduling results, not `Usually` results.

Thus the condition used in defining `Usually` does nothing to the
filter; the whole construction is schedulable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Epoch

-- begin internal

open Foundry

private theorem installable_by_schedule : BySchedule Installable := by
  refine (Ep.ready_by_schedule.and Ep.stocked).mono ?_
  rintro _ ⟨hr, S, h, hs, he⟩
  have ha : anchor.Good Ep.κ :=
    Classical.epsilon_spec (p := Anchor.Good Ep.κ) (he ▸ assemble canMark h hs)
  refine ⟨ha, ?_, PostOffice.anchor_supply ha⟩
  exact fun n => Classical.epsilon_spec (remote ha n _ (by positivity))

-- end internal

public theorem usual_eq_tails : usual = tails := /-impl-/ by
  unfold usual
  exact inf_of_le_left (Filter.le_principal_iff.mpr installable_by_schedule)

end Epoch

public theorem Usually.bySchedule {P : [Epoch] → Prop} (h : Usually P) : BySchedule P := by
  unfold Usually at h
  rw [Epoch.usual_eq_tails] at h
  exact h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
