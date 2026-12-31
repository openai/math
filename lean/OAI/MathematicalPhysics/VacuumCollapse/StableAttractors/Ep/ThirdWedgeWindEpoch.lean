module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindCompare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.LowContact
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

-- internal

/-!
# Uniform through epochs

Collect the stationary zoom comparison, high regularity and
contact estimates used at epoch level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open scoped Tactic.Generic

open Wedge Ray Cyl

theorem station_winds : Usually (Ev station.Winds) := /-impl-/ by
  generic e =>
    have := demand% ready
    exact (demand% station_good).mono fun h => h.winds

theorem flatStation_winds : Usually flatStation.Winds := /-impl-/ by
  generic e =>
    have := demand% ready
    exact (demand% flatStation_good).winds

-- begin internal

private theorem uniform : Usually (Station.Uniform station flatStation) := by
  generic e =>
    have := demand% ready
    exact (demand% station_cvg).uniform (demand% flatStation_winds) (demand% station_winds)

private theorem soft : Usually (∀ ε > 0, Ev (Station.soft ε flatStation station)) := by
  generic e =>
    have := demand% ready
    exact (demand% station_cvg).soft (demand% flatStation_good) (demand% station_good)
      (demand% station_rates)

-- end internal

theorem station_wideZoom :
    Usually (∀ n : ℋ ℤ,
      Zoom.FollowsZoom station.wideZoom (n * Δ) flatStation.wideZoom) := /-impl-/ by
  generic e =>
    intro n
    rw [← (demand% flatStation_period)]
    have u := demand% uniform
    exact u.winds.follows_wide u.ev (demand% soft) n

/-- Aligned metric in ordinary compactum. -/
theorem station_aligned :
    Usually (∃ C : ℝ, Ev (∀ x ∈ tube 1,
      temporalSize (station.orbit.aligned x) ≤ C ∧
      ‖tape (8*cfg.N) station.orbit.aligned x‖ ≤ C)) := /-impl-/ by
  generic e =>
    obtain ⟨C, -, b⟩ := (demand% uniform).bounds (k := 8*cfg.N) (by push_cast; exact le_rfl)
    exact ⟨C, b⟩

theorem station_contact :
    Usually (∃ C > 0, Ev (∀ t (x : X 3), ‖x‖ ≤ 0.01 → ∀ q, q ≠ 0 →
      ContactBounds cfg.N rates C (x 0) (X.tail x) q
        (rhs station.orbit.aligned 0 t (focus+x, q)))) := /-impl-/ by
  generic e =>
    have u := demand% uniform
    have := u.winds.rates.many
    have k : (↑(cfg.N+2 : ℕ) : ℕ∞) ≤ 8*cfg.N := by norm_cast; omega
    obtain ⟨M, -, hm⟩ := u.bounds k
    obtain ⟨C, hC, H⟩ := contactBounds u.winds.rates M
    refine ⟨C, hC, ?_⟩
    evt [u.ev, hm, demand% station_rates] with h ht s
    change station.v = flatStation.v at s
    intro t
    refine H _ t (fun x hx => ?_) (s ▸ h.skew_zero t)
    have p : X.cons t (focus+x) ∈ tube 1 :=
      (Station.near_focus (by simpa using hx)).le
    push_cast at k
    exact ⟨(h.aligned_temporal _ p).of_le k, ht _ p⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
