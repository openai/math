module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Form
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Tangent

-- internal

/-!
# Ray jet steering

V H4; see `Form.lean`.

At a station controlled in twist 1, any smooth background representative
of low jets gives steering of all jets, for every multiplier on or outside
the unit circle.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer

set_option autoImplicit false

variable {c : Source.Config} [r : c.Ready] {s : Station c}

include r

theorem strong (hg : s.Good) (hc : s.Controlled) : Strong s.orbit := /-impl-/
  AtStation.strong hg hc

theorem steerable (hg : s.Good) (hc : s.Controlled) : Steerable s.orbit := /-impl-/
  Strong.steerable (strong hg hc) (fun _ m => (AtStation.tangent hg m).toNull)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer
