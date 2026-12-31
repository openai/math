module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedgeDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsGeom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMarginSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight

-- internal

/-!
# Off-axis and margin API (given wedges)

`OffAxis` means distance to the axis has no power gain.
We can measure this using the stationary chart or actual chart,
at same time or comparing to the whole axis.
Combine with drum-pair margins to cover a whole ball (no-loss-in-powers
radius) at the next level; see `Wedges.margin`, `inside`.
For `Ep.wedges` itself see `WorldAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Wedge Set
open Fourth (Margin)
open Cyl hiding radial

theorem dist_focus (x : X 4) :
    dist x (X.cons (x 0) focus) = ‖X.tail x - focus‖ := /-impl-/
  dist_cons_tail x focus

namespace Wedges
open scoped Dominance Sat.Tactic VDom
variable [Epoch] (h : Wedges)
include h

theorem off_pole (x : ℋ (X 4)) :
    OffAxis x ↔ K.Lo 0 (dist x (poleAxis (x 0))) := /-impl-/ by
  have t : ¬ K.Lo 0 (dist (poleAxis (x 0)) (station.orbit.ray (x 0))) :=
    h.close (X.cons (x 0) focus)
  change K.Lo 0 (dist x (station.orbit.ray (x 0))) ↔ _
  constructor <;> intro hx <;> vdom [hx, t]

theorem off_actual (x : ℋ (X 4)) :
    OffAxis x ↔ K.Lo 0 (X.tail (chartInv x) - focus) := /-impl-/
  (h.off_pole x).trans (h.off_chart h.near_actual x)

theorem off_station (x : ℋ (X 4)) :
    OffAxis x ↔ K.Lo 0 (X.tail (station.orbit.psi x) - focus) := /-impl-/
  h.off_chart h.near_station x

theorem off_margin {x : ℋ (X 4)} (hx : OffAxis x) :
    ∃ δ : ℋ ℝ, Margin δ ∧ ∀ y : ℋ (X 4), Ev (dist x y ≤ δ) → OffAxis y := /-impl-/ by
  refine Exists.imp (fun _ => And.imp_right And.right) (Margin.saturate
    (P := fun δ => ∀ y : ℋ (X 4), Ev (dist x y ≤ δ) → OffAxis y) (by unfold OffAxis; sati) ?_)
  intro δ _ tiny y e
  rw [h.off_station] at hx ⊢
  have l : ordinary.Dom (dist (station.orbit.psi x) (station.orbit.psi y)) (dist x y) :=
    h.unchart_dist_dom h.near_station x y
  have t : Ev (dist (X.tail (station.orbit.psi x)) (X.tail (station.orbit.psi y)) ≤
      dist (station.orbit.psi x) (station.orbit.psi y)) :=
    Ev.all (by intro; rw [dist_eq_norm, dist_eq_norm, ← X.tail_sub]; exact X.norm_tail_le _)
  vdom [hx, l, tiny, e, t]

/-- Margin away from whole axis. -/
theorem off_iff (x : ℋ (X 4)) {a : ℋ ℝ} (ha : Ev (a ∈ levels)) :
    OffAxis x ↔ ∃ δ : ℋ ℝ, Ev (0 < δ) ∧ K.Lo 0 δ ∧
      Ev (∀ y ∈ wedge a \ Wpunct a, δ ≤ dist x y) := /-impl-/ by
  obtain ⟨_, m⟩ := h.geom
  constructor
  · intro hx
    obtain ⟨δ, d, t⟩ := h.off_margin hx
    refine ⟨δ, d.1.mono (fun h => h.1), d.2, Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_⟩
    by_contra e
    have f := (h.off_pole y).mp (t y ((Ev.not_iff.mpr e).mono fun p => (lt_of_not_ge p).le))
    have i : Ev (dist y (poleAxis (y 0)) = 0) := by
      evt [m, hy, ha]
      exact dist_eq_zero.mpr (by
        by_contra n
        exact hy.2 (((m.level _ ha).punct _).mpr ⟨hy.1, n⟩))
    dominance only [f, i]
  · rintro ⟨δ, p, l, t⟩
    have i : Ev (δ ≤ dist x (poleAxis (x 0))) := by
      evt [m, t, ha]
      have u := m.level _ ha
      exact t _ ⟨u.pole _, fun j => ((u.punct _).mp j).2 (by rw [m.pole_time])⟩
    exact (h.off_pole x).mpr (by dominance only [p, l, i])

theorem off_of_ball {x : ℋ (X 4)} {δ a : ℋ ℝ} (ha : Ev (a ∈ levels))
    (ht : Ev (0 < δ)) (hh : K.Lo 0 δ)
    (hb : Ev (Metric.closedBall x δ ⊆ Wpunct a)) : OffAxis x := /-impl-/ by
  refine (h.off_iff x ha).mpr ⟨δ, ht, hh, ?_⟩
  evt [hb]
  intro y hy
  by_contra! e
  exact hy.2 (hb (Metric.mem_closedBall'.mpr e.le))

theorem away_cavity {x : ℋ (X 4)} {a : ℋ ℝ} (ha : Ev (a ∈ levels))
    (hw : Ev (x ∈ work a)) (hx : ¬ Cv (dist x (station.orbit.ray (x 0))) 0) :
    Ev (x ∈ Wpunct a) := /-impl-/ by
  obtain ⟨_, m⟩ := h.geom
  rw [cv_zero_iff] at hx
  have t := (h.off_pole x).mp (by unfold OffAxis; dominance! only [hx])
  have e : Ev (dist x (poleAxis (x 0)) ≠ 0) := by dominance only [t]
  have far : Ev (rimDelta ^ (0.6 * cfg.α) < dist x (station.orbit.ray (x 0))) := by
    simp only [dist_eq_norm] at hx ⊢
    dominance only [hx, cfg.α_pos, h.deltaPos, cv_zero_iff.mp h.deltaCv]
  evt [ha, m, e, far, hw]
  have u := m.level _ ha
  exact (u.punct _).mpr ⟨by_contra fun n => far.not_ge (u.cavity _ hw n), dist_ne_zero.mp e⟩

/-- Privacy band at any larger level. -/
theorem margin {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b)
    {x : ℋ (X 4)} (hw : Ev (x ∈ wedge a)) (hx : OffAxis x) :
    ∃ δ : ℋ ℝ, Margin δ ∧ Ev (Metric.closedBall x δ ⊆ Wpunct b) := /-impl-/ by
  obtain ⟨_, m⟩ := h.geom
  simp only [Wpunct_def]
  refine h.toRims.margin h.near_actual h.near_actual ha hb hab
    (p := chartInv x)
    (by evt [m, hw]; exact ((m.level _ ha).wedge_mem x).mp hw)
    ?_ ((h.off_actual x).mp hx)
  have e := m.mono fun w => w.right x
  change ¬ K.Lo 0 (dist x (chart (chartInv x)))
  vdom [e]

/-- Privacy band from inside the stationary horizon. -/
theorem inside {b : ℝ} (hb : b ∈ levels) (hb' : 0.1 < b)
    {x : ℋ (X 4)} (hi : Ev (gap (station.H .inner) x ≤ 0)) (hx : OffAxis x) :
    ∃ δ : ℋ ℝ, Margin δ ∧ Ev (Metric.closedBall x δ ⊆ Wpunct b) := /-impl-/ by
  obtain ⟨_, m⟩ := h.geom
  simp only [Wpunct_def]
  let p : ℋ (X 4) := station.orbit.psi x
  refine h.toRims.margin h.near_station h.near_actual levMin hb hb' (p := p)
    (by evt [m, hi]; exact m.drum_inside _ levMin _ hi)
    ?_ ((h.off_station x).mp hx)
  have e : Ev (station.orbit.phi p = x) := (h.inverse_chart h.near_station).mono fun i => i.2 x
  change ¬ K.Lo 0 (dist x (chart p))
  vdom [e, h.close p]

/-- Transfer from fixed drum used in the uncut stage. -/
theorem from_uncut {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b)
    {x : ℋ (X 4)} (hw : Ev (chartInv x ∈ (drum a).wedge)) :
    Ev (x ∈ wedge b) := /-impl-/ by
  obtain ⟨_, m⟩ := h.geom
  evt [m, hw, h.delta_slack hab] with m hw e
  exact ((m.level b hb).wedge_mem x).mpr
    ((m.pair m.station_near m.near a ha b hb hab (.inr e)).wedge hw)

/-- Transfer to fixed drum used in the uncut stage. -/
theorem to_uncut {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b)
    {x : ℋ (X 4)} (hw : Ev (x ∈ wedge a)) :
    Ev (chartInv x ∈ (drum b).wedge) := /-impl-/ by
  obtain ⟨_, m⟩ := h.geom
  evt [m, hw, h.delta_slack hab] with m hw e
  exact (m.pair m.near m.station_near a ha b hb hab (.inr e)).wedge
    (((m.level a ha).wedge_mem x).mp hw)

end Wedges

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
