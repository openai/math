module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneMiter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.Serial.Serial

-- internal

/-!
# Preliminary sills

Dependency: downstream of seats, before wires.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

section

variable [Epoch]

@[expose] def sillPre : ℋ (Addr → Sill) :=
  fun a => Sill.make stationI (seat a).x (seat a).A

/-- Properties of preliminary gates. -/
class PreliminarySills : Prop where
  seat_eq {a : ℋ Addr} :
    Ev (a ∈ board.gates) →
    Ev ((sillPre a).x = (seat a).x ∧ (sillPre a).coframe = (seat a).A)
  /-- Readiness at the gate itself (without periodic translation). -/
  ready_base {p : ℋ Port} :
    Ev (board.HasPort p) →
    Sill.Ready (sillPre p.gate) stationI (optic.label p) (optic.chirp p)

end

open Tune Tune.Serial Sill -- internal

theorem preliminarySills : Usually PreliminarySills := /-impl-/ by
  apply Usually.mono Serial.stage
  intro ep st
  constructor
  · intro a ha
    exact (good ha).make_coframe.mono fun h => ⟨make_x .., h⟩
  · intro p hp
    exact Serial.ready hp (good (gate hp)).solid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
