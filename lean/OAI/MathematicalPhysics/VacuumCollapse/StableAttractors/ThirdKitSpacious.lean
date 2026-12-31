module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Nominal axis clearance

Station-ray helpers shared by lens tracking and interior propagation.
Work only in nominal geometry (e.g. independent of any chart tuning).
The station axis here is `station.orbit.ray`. `Kit.Spacious` means
ordinary clearance from it, not just inverse-subpower. In particular
each knot and a forward interval on each non-printing cast are spacious.
At a spacious contact of casts involving a ruling, silence applies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

variable [Epoch]

namespace Ep.Rims

theorem lip_stat (r : Rims) (x y : ℋ (X 4)) :
    ordinary.Dom (dist (station.orbit.phi x) (station.orbit.phi y)) (dist x y) := /-impl-/
  r.chart_dist_dom r.near_station x y

theorem lip_stat_inv (r : Rims) (x y : ℋ (X 4)) :
    ordinary.Dom (dist (station.orbit.psi x) (station.orbit.psi y)) (dist x y) := /-impl-/
  r.unchart_dist_dom r.near_station x y

theorem lip_stat_rel (r : Rims) (x y : ℋ (X 4)) :
    ordinary.Dom (dist (X.tail (station.orbit.psi x) - Cyl.focus)
      (X.tail (station.orbit.psi y) - Cyl.focus)) (dist x y) := /-impl-/ by
  refine Gauge.Dom.trans (.of_le ?_) (r.lip_stat_inv x y)
  evt []
  simpa [dist_eq_norm] using X.norm_tail_le (station.orbit.psi x - station.orbit.psi y)

theorem lip_ray (r : Rims) (t s : ℋ ℝ) :
    ordinary.Dom (dist (station.orbit.ray t) (station.orbit.ray s)) (dist t s) := /-impl-/ by
  simpa [dist_eq_norm, ← X.cons_sub, X.norm_cons] using!
    r.lip_stat (X.cons t Cyl.focus) (X.cons s Cyl.focus)

end Ep.Rims

namespace Kit
open scoped VDom

open Ep

/-- Macroscopic clearance from the station axis. -/
abbrev Spacious (x : ℋ (X 4)) : Prop :=
  ordinary.Dom (1 : ℋ ℝ) (dist x (station.orbit.ray (x 0)))

namespace Spacious
open scoped Dominance

variable {x y : ℋ (X 4)}

/-- In particular off-axis in the sense of inverse-subpower clearance. -/
theorem off (hx : Spacious x) :
    K.Lo 0 (dist x (station.orbit.ray (x 0))) := /-impl-/ by
  unfold Spacious at hx
  dominance! only [hx]

theorem move_small (r : Rims) (hx : Spacious x)
    (e : ¬ ordinary.Dom (1 : ℋ ℝ) (dist y x)) : Spacious y := /-impl-/ by
  unfold Spacious at hx ⊢
  vdom! [e, hx, r.lip_ray (y 0) (x 0)]

theorem move (r : Rims) (hx : Spacious x) (e : Close y x) : Spacious y := /-impl-/
  move_small r hx (by vdom [e])

-- begin internal

private theorem of_const {C : ℝ} (p : 0 < C)
    (h : Ev (C⁻¹ ≤ dist x (station.orbit.ray (x 0)))) : Spacious x := by
  unfold Spacious
  vdom! [inv_pos.mpr p, h]

-- end internal

theorem knot (sp : Spacing) {k : ℋ Knot} (hk : Ev k.Ok) : Spacious k.pt := /-impl-/ by
  obtain ⟨_, p, h⟩ := sp.atlas_pos
  exact of_const p ((h.and hk).mono fun ⟨a, ok⟩ => (a.knot ok).axis)

theorem future (sp : Spacing) {c : ℋ Cast} {t : ℋ ℝ}
    (h : Cast.Here c t) (no : Ev (¬ c.Printing)) (ge : Ev (c.u - design.τ ≤ t)) :
    Spacious (c.pt t) := /-impl-/ by
  obtain ⟨_, p, f⟩ := sp.cast_flight h.ok
  apply of_const p
  evt [f, no, ge, h.has] with f no ge ht
  exact f.axis no ht.finish ge

end Spacious

theorem rule_here {l : ℋ Lens} {t : ℋ ℝ} (hl : Ev l.Ok)
    (ht : Ev (t ∈ (l.ruling .interior).times)) :
    Cast.Here (.rule l) t := /-impl-/ by
  refine ⟨hl, ?_⟩
  evt [ht]
  exact ⟨ht, fun h => (h ⟨_, rfl⟩).elim, by rintro ⟨_, _, h⟩; cases h⟩

theorem rule_not_printing {l : ℋ Lens} : Ev (¬ (Cast.rule l).Printing) := /-impl-/ by
  evt []
  rintro ⟨_, _, h, _⟩
  cases h

/-- At a spacious point, contact of a ruling with a distinct cast
places us at the ruling's origin (up to power errors). Indeed by
clearance, the ruling is live, so silence applies. -/
theorem Spacious.contact (sp : Spacing) (r : Rims) {x : ℋ (X 4)} (f : Spacious x)
    {c : ℋ Cast} {t : ℋ ℝ} (hc : Cast.Here c t) (m : Close x (c.pt t))
    {l : ℋ Lens} {s : ℋ ℝ} (o : Cast.Here (.rule l) s)
    (e : Close x ((Cast.rule l).pt s)) (ne : Ev (c ≠ .rule l)) :
    Close x l.pt ∧ Close s l.t := /-impl-/ by
  have here := f.move r (y := (Cast.rule l).pt s) (by vdom [e])
  have live := (sp.depth.axis o rule_not_printing).mpr here.off
  have base := (sp.silence.cast live hc ne (by vdom [e, m])).1
  have p : Close ((Cast.rule l).pt s) l.pt := (sp.cast_base o.ok base).1
  exact ⟨by vdom [e, p], base⟩

theorem Spacing.track_here (sp : Spacing) {p : ℋ Port} {i : ℋ ℤ} {c : ℋ Cast} {t : ℋ ℝ}
    (h : Ev (OnTrack p i c t)) : Cast.Here c t := /-impl-/ by
  obtain ⟨_, _, a⟩ := sp.atlas_pos
  have d := (a.and h).mono fun e => e.1.track e.2
  exact ⟨d.mono And.left, d.mono fun z => z.2.1⟩

theorem Spacious.track (sp : Spacing) {p : ℋ Port} {i : ℋ ℤ} {c : ℋ Cast} {t : ℋ ℝ}
    (h : Ev (OnTrack p i c t)) (no : Ev (¬ c.Printing)) : Spacious (c.pt t) := /-impl-/ by
  refine .future sp (sp.track_here h) no ?_
  obtain ⟨_, _, a⟩ := sp.atlas_pos
  evt [a, h]
  obtain ⟨l, r⟩ := abs_le.mp (a.track h).2.2
  linarith only [l, r]

end Kit

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
