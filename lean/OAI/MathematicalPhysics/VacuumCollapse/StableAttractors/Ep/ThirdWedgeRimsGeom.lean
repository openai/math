module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Stock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMarginSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Robust -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorking

-- internal

/-!
# Geometry of epoch domains (given rims)

Transferring guards, covering a margin between plays (including
under chart changes), and other consequences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Set Wedge
open Cyl hiding radial

-- begin internal

open Filter Topology

-- end internal

theorem dist_cons_tail (x : X 4) (u : X 3) :
    dist x (X.cons (x 0) u) = ‖X.tail x - u‖ := /-impl-/ by
  nth_rw 1 [← X.cons_tail x]
  rw [dist_eq_norm, ← X.cons_sub, X.norm_cons]
  simp

section
open scoped Dominance VDom
variable [Epoch]

section
variable [Cur] {C : ℝ}

theorem RimAt.drum (h : RimAt C) {a : ℝ} (ha : a ∈ levels) :
    WellPlayed C station.orbit.pose a (Ep.drum a) := /-impl-/
  h.play h.station_near _ ha

theorem RimAt.drum_pair (h : RimAt C) {a b : ℝ} (ha : a ∈ levels)
    (hb : b ∈ levels) (hab : a < b) :
    RimPair C a b (Ep.drum a) (Ep.drum b) := /-impl-/
  h.pair h.station_near h.station_near _ ha _ hb hab (.inl rfl)

theorem WellPlayed.guards {z : ℝ → Source.Pose cfg} {a : ℝ} {D : Drum}
    (h : WellPlayed C z a D) (hd : 0 < rimDelta) :
    D.Guards station.orbit.aligned D.full := /-impl-/
  ⟨_, div_pos hd (inv_pos.mp h.sturdy.pos), h.guard⟩

end

/-- Guard transfer at any gauge covering the width, with tiny error
relative to the radial margin. -/
theorem Rims.guard (h : Rims) (hr : Source.Good cfg rates) {G : Gauge}
    (hw : G.Dom rimWidth 1)
    {z : ℋ (ℝ → Source.Pose cfg)} (hz : Ev (Nearby z))
    {a : ℋ ℝ} (ha : Ev (a ∈ levels))
    {p : ℋ (X 4)} {m : ℋ (Mat 4)}
    (hp : Ev (p ∈ (play (Source.chart z) a).full))
    (hm : Ev m.Symm)
    (he : ¬ G.Dom rimDelta (dist m (station.orbit.aligned p)))
    (ht : ordinary.Dom (temporalSize (station.orbit.aligned p)) 1)
    (hg : Drum.Supply G cfg (play (Source.chart z) a) m p) :
    Ev ((play (Source.chart z) a).GuardsAt (rimDelta^2) m p) := /-impl-/ by
  let D : ℋ Drum := play (Source.chart z) a
  obtain ⟨C, pc, r⟩ := h.point_pos
  have g : Ev (WellPlayed C z a D) := by evt [hz, ha, r]; exact r.play hz _ ha
  have s := g.mono fun x => x.sturdy.toSound
  have w : G.Dom (D.upper-D.lower) 1 := by
    simp only [D, play]
    have bd : Ev (0 ≤ a) := ha.mono fun m => le_trans (by norm_num) m.1
    dominance only [hw, bd, ha.mono (fun x => x.2)]
  have l : G.Dom (fderiv ℝ D.r p) 1 := by
    have b : Ev (‖fderiv ℝ D.r p‖ ≤ C*C) := by
      evt [hz, r]
      let c : NNReal := ⟨C, pc.le⟩
      have a₀ : LipschitzWith c radial := LipschitzWith.of_dist_le_mul r.lip
      have a₁ : LipschitzWith c (Source.chart z) := LipschitzWith.of_dist_le_mul (r.fits hz).lip
      simp only [D, play, fderiv_sub_const]
      exact norm_fderiv_le_of_lipschitz ℝ (a₀.comp a₁)
    dominance only [b]
  simp only [dist_eq_norm] at he
  have d := h.deltaPos
  have t := cv_zero_iff.mp h.deltaCv
  have p₀ : 0 < Drum.gapRate rates := eventually_const.mp (s.mono fun x => x.gapRate_pos)
  have i : Ev (D.GuardsAt (rimDelta/C) (station.orbit.aligned p) p) :=
    by evt [g, hp]; exact g.guard _ hp
  have m := Drum.guardsAt_perturb s (Ev.all rfl) hr w l (d.mono fun x => div_pos x pc)
    (by dominance only [he, pc]) i ht hm (by dominance only [he, t]) (fun _ => hg)
  have b : Ev (rimDelta^2 ≤ Drum.gapRate rates) := by dominance only [p₀, t]
  have c : Ev (rimDelta^2 ≤ rimDelta/C/2) := by dominance only [d, t, pc]
  evt [s, m, b, c]
  exact m.weaken s (le_min b c)

theorem Rims.inverse_chart (h : Rims) {z : ℋ (ℝ → Source.Pose cfg)}
    (hz : Ev (Nearby z)) :
    Ev (Function.LeftInverse (Source.unchart z) (Source.chart z) ∧
        Function.RightInverse (Source.unchart z) (Source.chart z)) := /-impl-/ by
  obtain ⟨_, hc⟩ := h.point
  evt [hc, hz]
  have v := (hc.fits hz).valid
  exact ⟨fun _ => Source.unchart_chart (v _), fun _ => Source.chart_unchart (v _)⟩

/-- Distance to the chart's axis. -/
theorem Rims.off_chart (h : Rims) {z : ℋ (ℝ → Source.Pose cfg)}
    (hz : Ev (Nearby z)) (x : ℋ (X 4)) :
    K.Lo 0 (dist x (Source.chart z (X.cons (x 0) focus))) ↔
      K.Lo 0 (X.tail (Source.unchart z x) - focus) := /-impl-/ by
  let a : ℋ (X 4) := X.cons (x 0) focus
  change K.Lo 0 (dist x (Source.chart z a)) ↔ _
  have e : Ev (dist (Source.unchart z x) a = ‖X.tail (Source.unchart z x) - focus‖) :=
    Ev.all (dist_cons_tail ..)
  have i := h.inverse_chart hz
  constructor
  · intro hx
    vdom [h.chart_dist_dom hz (Source.unchart z x) a, hx, e, i.mono (fun v => v.2 x)]
  · intro hx
    vdom [h.unchart_dist_dom hz x (Source.chart z a), hx, e, i.mono (fun v => v.1 a)]

/-- Off-axis margin to a larger level (in comoving coordinates). -/
theorem Rims.puncture (h : Rims)
    {z w : ℋ (ℝ → Source.Pose cfg)} (hz : Ev (Nearby z)) (hw : Ev (Nearby w))
    {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b)
    {p q : ℋ (X 4)} (hp : Ev (p ∈ (play (Source.chart z) a).wedge))
    (t : ¬ K.Lo 0 (dist q p))
    (hr : K.Lo 0 (X.tail p - focus)) :
    Ev (let E := play (Source.chart w) b; q ∈ E.wedge ∩ E.punct) := /-impl-/ by
  obtain ⟨C, c, hc⟩ := h.point_pos
  have np : Ev (X.tail p - focus ≠ 0) := by dominance only [hr]
  have bnd : Ev (dist q p ≤ (b-a)*rimDelta/C *
      ‖X.tail p - focus‖ ^ (2 * cfg.N)) := by
    have ba := sub_pos.mpr hab
    generalize b - a = g at ba ⊢
    dominance only [t, ba, h.deltaPos, h.deltaMag, c, hr]
  evt [hc, h.delta_slack hab, np, hz, hw, hp, bnd] with hc gap np hz hw hp bnd
  exact (hc.pair hz hw _ ha _ hb hab (.inr gap)).margin p ⟨hp, sub_ne_zero.mp np⟩ bnd

/-- Off-axis margin to a larger level (in lab frame).
Test in a lower level, possibly built with another chart, and allow
a power-size error in the location. -/
theorem Rims.margin (h : Rims)
    {z w : ℋ (ℝ → Source.Pose cfg)} (hz : Ev (Nearby z)) (hw : Ev (Nearby w))
    {a b : ℝ} (ha : a ∈ levels) (hb : b ∈ levels) (hab : a < b)
    {p x : ℋ (X 4)} (hp : Ev (p ∈ (play (Source.chart z) a).wedge))
    (hx : ¬ K.Lo 0 (dist x (Source.chart w p)))
    (hr : K.Lo 0 (X.tail p - focus)) :
    ∃ d : ℋ ℝ, (Ev (0 < d ∧ d ≤ 1) ∧ K.Lo 0 d) ∧
      Ev (let E := play (Source.chart w) b
          Metric.closedBall x d ⊆ Source.chart w '' (E.wedge ∩ E.punct)) := /-impl-/ by
  let E : ℋ Drum := play (Source.chart w) b
  refine Exists.imp (fun _ => And.imp_right And.right) (Fourth.Margin.saturate_ev
    (P := fun d => Metric.closedBall x d ⊆ Source.chart w '' (E.wedge ∩ E.punct)) ?_)
  -- When d has a power gain, transfer y to p up to a power
  -- gain; this fits within the pair margin.
  intro d _ small
  have i := h.inverse_chart hw
  refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_
  have l := h.unchart_dist_dom hw y (Source.chart w p)
  have e := i.mono fun v => v.1 p
  have t : ¬ K.Lo 0 (dist (Source.unchart w y) p) := by vdom [l, small, hy, hx, e]
  evt [i, h.puncture hz hw ha hb hab hp t hr] with i j
  exact ⟨_, j, i.2 y⟩

/-- Cover drum cove by an infinitesimal patch. -/
theorem Rims.coveCv (h : Rims)
    {D : ℋ Drum} (hs : Ev D.Sound) (hd : Ev (D.patch = rimPatch))
    {p : ℋ (X 4)} (hp : Ev (p ∈ D.cove (20*D.tail))) :
    Cv (X.tail p) focus := /-impl-/ by
  have b : Ev (‖X.tail p-focus‖ ≤ rimPatch) := by
    evt [hs, hd, hp]
    simpa [Drum.rel, hs.center, hd] using (hs.cove_rel hp).le
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr
    (squeeze_zero' (Ev.all (norm_nonneg _)) b h.patchCv)

/-- Subpower smooth estimates on the working radius. -/
theorem Rims.graph_bd (h : Rims) {a : ℋ ℝ} (ha : Ev (a ∈ levels))
    {g : ℋ Horizon} (hg : Ev (WorkGraph a g))
    (n : ℕ) {x : ℋ (X 4)} (hx : Ev (0.01 ≤ rad x)) :
    K.Bd 0 (tape n g x) := /-impl-/
  work_graph_bd h ha hg n hx

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
