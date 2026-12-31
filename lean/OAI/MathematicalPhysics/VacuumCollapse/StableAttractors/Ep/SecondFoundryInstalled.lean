module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondCfg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRelease -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod

-- internal

/-!
# The station with installed flat site (Foundry) and remote-corrected sequence
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- The flat-jet station. -/
def flatStation [Epoch] : Station cfg := /-impl-/
  Foundry.anchor.s

/-- The sequence approaching `flatStation`, with actual messages having
successively higher moments. -/
def stationAt [Epoch] : ℕ → Station cfg := /-impl-/
  Foundry.release Foundry.anchor

/-- The station: after flat installation and remote correction.
Nonstandard sequence, chosen slowly varying so it pays for e.g. message
bounds. See `Specs`. -/
abbrev station [Epoch] : ℋ (Station cfg) := stationAt (slow 0)

abbrev rates [Epoch] := flatStation.v

/-- Site of gate installation. -/
def site [Epoch] : X 4 := /-impl-/
  Foundry.anchor.d.site

abbrev gateTime [Epoch] := site 0

/-- Cluster radius, infinitesimal but sending smooth flatness to negligible
(even on balls with radii a fixed positive power of this). -/
def cluster [Epoch] : ℋ ℝ := /-impl-/
  Foundry.radius Foundry.anchor

theorem cluster_pos [Epoch] [Cur] : 0 < cluster := /-impl-/
  (Foundry.radius_spec Foundry.anchor).1.1

theorem cluster_mag [Epoch] : K.Mag 0 cluster := /-impl-/
  (Foundry.radius_spec Foundry.anchor).1.2.1

theorem cluster_cv [Epoch] : Cv cluster 0 := /-impl-/
  (Foundry.radius_spec Foundry.anchor).1.2.2

theorem early_cluster : Early 40000001 (fun [_] => (@cluster _)) := /-impl-/
  Foundry.early_anchor.map (fun a => @Foundry.radius _ a.2)

theorem early_Δ : Early 40000001 Δ := /-impl-/
  Foundry.early_anchor.map (fun a => max 1 a.2.s.L)

theorem early_flatStation : Early 40000001 (fun [_] =>
    (⟨cfg, flatStation⟩ : Σ c, Station c)) := /-impl-/
  Foundry.early_anchor.map (fun a => (⟨_, a.2.s⟩ : Σ c, Station c))

theorem early_stationAt : Early 40000001 (fun [_] =>
    (⟨cfg, stationAt⟩ : Σ c, ℕ → Station c)) := /-impl-/
  Foundry.early_anchor.map (fun a => (⟨_, Foundry.release a.2⟩ : Σ c, ℕ → Station c))

theorem early_site : Early 40000001 site := /-impl-/
  Foundry.early_anchor.map (fun a => a.2.d.site)

/-- Readiness from scheduling; does not use installation. -/
theorem ready : Usually cfg.Ready := /-impl-/
  ready_by_schedule.usually

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
