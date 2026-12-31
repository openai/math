module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radiation.CovRadiation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleWheel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass.CohBox
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseGas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohPrelude -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Antenna -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.Modulator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cov.View -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleTrialAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheelAPI

-- internal

/-!
# Radiation map construction

[V] D2, D3, D8.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radiation

set_option autoImplicit false

variable [Cut] [Run]
attribute [local instance] Run.curr

open Cov Stat -- internal

attribute [local instance] Beam.slot_nonempty -- internal

theorem available {m : ℋ (X 4 → Mass.Box)} {M : ℋ (X 4 → Stat.MOp)}
    (hm : Mass.Family m M) : Radiation.Available wheel M := /-impl-/ by
  intro q hq
  let d : ℋ (X 4 → Stage) := fun x => ⟨wheel x, m x, M x⟩
  have hp : Promoter d q :=
    { bg := fun hv => wheel_background hv
      family := hm
      cont := wheel_cont
      admits := hq
      banked := fun _ hv => ⟨_, bank_wheel hv⟩ }
  -- Parameter choice; each input in our domain gets a live show.
  obtain ⟨τ, H, issue⟩ := hp.run
  have venues (v : ℋ (X 4)) (hv : Ev (v ∈ cube)) : Venue (tune τ H (d v)) (q v) :=
    ⟨(fun [_] => hq.zero v), fun x hx he => (issue v hv x hx he).toTicket⟩
  refine ⟨Wire, inferInstance, inferInstance, _, wire_card, hp.stable venues, fun v hv => ?_⟩
  let s : ℋ (Studio τ) := tune τ H (d v)
  have venue := venues v hv
  have tuned (x : ℋ Input) (h : LiveShow s x) : Tuned s x (goalExp τ) :=
    ⟨h.toTicket, h.short, h.calibrated, h.split.goal.1, h.split.goal.2⟩
  refine ⟨venue.law ?_ ?_, ?_⟩
  · -- Mean: detector, then transfer.
    intro x hx he
    have h := issue v hv x hx he
    have hj := cut_top (h.split.hi.trans I_top)
    have ht := cut_mag h.split.pos.le
    exact (tuned x h).mean (h.mean
      (h.feeds.gas_packet hv _ hj ht)
      (h.feeds.gas_cut hv _ hj ht h.split.pos))
  · -- Lines: sharper estimate at blank.
    have b := venue.blank
    have ht : Tuned s 0 (-3) :=
      ⟨b, b.short, b.calibrate_blank, le_rfl, by norm_num [radExp]⟩
    exact ht.line
  · -- Plane test via comparator.
    intro p
    have ht := tuned _ (issue v hv (p, 0) (Ev.all p.property) Extra.zero)
    exact ⟨model s (p, 0), ht.airplay.sup_signal,
      ht.difference.field.up (ht.hi.le.trans (by norm_num [radExp])),
      fun x hx => ⟨_, ht.short.picture x hx⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radiation
