module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.SecondFoundryGate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundrySensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BurstPost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Place -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationSpectral -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundrySensor

-- internal

/-!
# Properties of the installed station (Foundry, Remote)

* `flatStation` is the Station with installed flat jet.
* `station` is an ultrasequence sampled very slowly from a sequence `stationAt`
  converging to `flatStation`, preserving **exactly** the metric on the closed
  interior of the inner horizon.

Bridge from these stations (intentionally low dependency cost, see
`Installed`) to their properties. These only use scheduling and the
installation condition built into `Usually`. For existence see
`Discharge`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Cyl MeasureTheory

/-- The scalar sensor detects unit-scaling of the station's own message.
Its patch also has geometric clearances. -/
structure Station.Senses {c : Source.Config} (S : Station c) (d : Passage.Design)
    (f : ER.TenF) (r : ℝ) : Prop where
  support : ∀ x ∈ tsupport f, 0.1 < rad x ∧ rad x < 0.4 ∧ gap (S.H .inner) x < 0
  away : ∀ x ∈ tsupport f, ∀ y, S.Shallow d y → r ≤ dist x y
  unit : ∀ y, S.orbit.LinOrbit (.ofProfile S.profile) y → (∫ x, ∑ i, f x i * y.g x i) = 1

namespace Ep

open Foundry -- internal

/-! ## Stability, installation constants and agreement -/

theorem flatStation_good : Usually flatStation.Good := /-impl-/
  withDepot fun h => h.good

theorem station_good : Usually (Ev station.Good) := /-impl-/
  withDepot fun h => .all h.sent.good

theorem flatStation_stable : Usually flatStation.Stable := /-impl-/
  withDepot fun h => h.stable

theorem station_stable : Usually (Ev station.Stable) := /-impl-/
  withDepot fun h => .all h.sent.stable

theorem flatStation_roomy : Usually (flatStation.Roomy design) := /-impl-/
  withDepot fun h => h.toGood.roomy

theorem station_roomy : Usually (Ev (station.Roomy design)) := /-impl-/
  withDepot fun h => h.roomy_ev

theorem rates_good : Usually (Source.Good cfg rates) := /-impl-/
  withDepot fun h => h.good.source

theorem station_horizon : Usually (Ev (station.H .inner = flatStation.H .inner)) := /-impl-/
  withDepot fun h => .all (h.sent.horizon h.good)

theorem rates_κ : Usually (rates.κ = κ) := /-impl-/
  withDepot fun h => h.rate

theorem station_rates : Usually (Ev (station.v = rates)) := /-impl-/
  withDepot fun h => .all h.sent.rates

theorem flatStation_period : Usually (flatStation.L = Δ) := /-impl-/
  withDepot fun h => (max_eq_right h.period).symm

theorem station_period : Usually (Ev (station.L = Δ)) := /-impl-/
  withDepot fun h => .all (h.sent.period.trans (max_eq_right h.period).symm)

theorem station_settings : Usually (Ev (station.par = flatStation.par)) := /-impl-/
  withDepot fun h => .all h.sent.settings

theorem station_slots : Usually (Ev (station.slots = flatStation.slots)) := /-impl-/
  withDepot fun h => .all h.sent.slots

theorem station_inside :
    Usually (Ev (∀ x, gap (flatStation.H .inner) x ≤ 0 →
      station.g .inner x = flatStation.g .inner x)) := /-impl-/
  withDepot fun h => .all h.sent.inside

theorem stationI_inside :
    Usually (Ev (∀ x, gap (flatStation.H .inner) x ≤ 0 →
      stationI x = flatI x)) := /-impl-/
  withDepot fun h => .all (h.sent.wide h.good)

theorem station_cvg : Usually (Station.Cvg station flatStation) := /-impl-/
  withDepot fun h => h.cvg

/-! ## Response to messages; amplitude sensor -/

theorem station_linOrbit :
    Usually (Ev (∀ φ, Source.Valid φ → ∃ y, station.orbit.LinOrbit (.ofProfile φ) y)) := /-impl-/
  withDepot fun h => .all (fun _ => h.sent.good.stable_cycle h.sent.stable)

theorem station_scale :
    Usually (Ev (∃ y, station.orbit.LinOrbit (.ofProfile station.profile) y)) := by
  apply Usually.mono (station_good.and station_linOrbit)
  rintro _ ⟨h, l⟩
  evt [h, l] with h l
  exact l _ h.profile

/-- The station message admits arbitrarily many primitives at subpower cost. -/
theorem station_mail : Usually (Packet.LeanMail station.profile) := /-impl-/
  withDepot fun h => h.mail

theorem ampSensor_smooth : Usually (ContDiff ℝ (⊤ : ℕ∞) ampSensor) := /-impl-/
  withDepot fun h => h.smooth

theorem ampSensor_compact : Usually (HasCompactSupport ampSensor) := /-impl-/
  withDepot fun h => h.compact

theorem ampSensor_interval : Usually (∀ x ∈ tsupport ampSensor, x 0 ∈ Set.Ioo 0 (Δ - 1)) := /-impl-/
  withDepot fun h => by
    obtain ⟨_, _, hc, _⟩ := h.margin_ev
    unfold Δ
    rw [max_eq_right h.period]
    exact fun x hx => (hc.support x hx).1

theorem ampSensor_senses :
    Usually (∃ r : ℝ, 0 < r ∧ flatStation.Senses design ampSensor r ∧
      Ev (station.Senses design ampSensor r)) := /-impl-/
  withDepot fun h => by
    obtain ⟨_, hr, hc, hm⟩ := h.margin_ev
    refine ⟨_, hr, ⟨fun x hx => (hc.support x hx).2, hc.away, h.paired⟩,
      hm.mono fun hh => ⟨fun x hx => (hh.support x hx).2, hh.away, h.paired_send⟩⟩

/-! ## Flatness on the cluster; sensor clearance -/

/-- Exact central readings. -/
theorem flatStation_flat : Usually (∀ j, Gate.read j flatI site = 0) := /-impl-/
  withDepot fun h => h.flat_wide

/-- All metric derivatives for gates converging to the site. -/
theorem station_gate_cv :
    Usually (∀ x : ℋ (X 4), Cv x site → CvJet ⊤ stationI x flatI site) := /-impl-/
  withDepot fun h => h.gate_cv

/-- Unadjusted station readings on the whole gate cluster are negligible. -/
theorem station_gate_negl :
    Usually (∀ (j : ℕ) (x : ℋ (X 4)) (b : ℝ), 0 < b →
      Ev (dist x site ≤ cluster ^ b) → K.Negl (Gate.read j stationI x)) := /-impl-/
  withDepot fun h => h.gate_negl

theorem flatStation_safePatch : Usually (flatStation.SafePatch design ampSensor readPatch) := /-impl-/
  withDepot fun h => h.patch

theorem station_safePatch : Usually (Ev (station.SafePatch design ampSensor readPatch)) := /-impl-/
  withDepot fun h => .all (h.sent.patch h.good h.patch)

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
