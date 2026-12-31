module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneProjection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGateBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcBearings

/-!
# Clearance and stability along the actual detector path

Take the copy whose detector is met at `gateTime` (others
reduce to this by periodicity). The nominal path is a kit
probe cast; the actual one uses the centered, aligned
`print0` metric as in `Print` (see also `Readout`). As in
`Projection`, work in comoving coordinates.
Use u for gate time, t₀ for launch; the public flight
uses relative time t - t₀.

* Reference path: placement in the kit and geometry
  supplied by the nominal flight.
* Clearance: along the nominal path and power-close
  comoving neighbors, with a ball margin. Off-axis
  clearance by kit silence; deep mimics handle clearance
  even at the deep scales where off-axis bounds are
  unsuitable. We're on the wedge side of the artificial
  inner boundary, allowing sharp metric comparison to feed
  the shell estimate. Thus we have path stability (`carry`),
  including derivatives.
* Detector data: the gate geometry identifies the initial
  data for backward tracing as power-close. Hence the path
  stability applies and the pitch can be normalized.

Next: reading off flight properties in `Readout`; and
`Enlargement`, verifying pre-targeting using only this
comparison plus stability on the reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe

set_option autoImplicit false

noncomputable section
open scoped Dominance Tactic.Generic VDom

open Ray Cyl Wedge Kit Gauge Set Target PhotoRay
open scoped Accelerate

local infix:50 " ≲ " => ordinary.Dom
open Ep renaming gateTime → u
open Target renaming launch → t₀

structure Rack [Epoch] : Prop extends Booth where
  gates : GateBases
  index : Ev (∀ a, (a ∈ board.gates ∧ (board.node a).detect) ↔ a ∈ Set.range detAddr)

lemma rack : Usually Rack := by
  generic e =>
    exact ⟨demand% booth, demand% gateBases, demand% board_detect⟩

variable [Epoch]

section
variable [Cur] (P : Fifth.Probe)

/-- Nominal probe cast. -/
abbrev film := PhotoRay.cast P

lemma film_time : (film P).u = u := by
  change gatePt (detAddr P) 0 0 = _
  simp [gatePt]

lemma plain : ¬ (film P).Printing := by rintro ⟨_, _, h, _⟩; cases h

omit [Cur] in
lemma not_rule : ¬ (film P).Rule := by rintro ⟨_, h⟩; cases h

omit [Cur] in
lemma not_stem : ¬ (film P).Stem := by rintro ⟨_, _, h⟩; cases h

abbrev limitTime := (film P).stop 50

/-- Reference path in comoving variables. -/
abbrev phase := (film P).sample

/-- Time range for path stability. -/
abbrev frame := Icc (-(2 * Δ) + t₀) (limitTime P)

lemma frame_window (s : ℝ) : s + t₀ ∈ frame P ↔ s ∈ probeWindow P := by
  simp [frame, probeWindow, probeStop, le_sub_iff_add_le, limitTime, film]

end

abbrev Framed (P : ℋ Fifth.Probe) (t : ℋ ℝ) := Ev (t ∈ frame P)

variable {s t : ℋ ℝ}

lemma Framed.between {P : ℋ Fifth.Probe} (h : Framed P s) (h' : Framed P t)
    {r : ℋ ℝ} (hr : Ev (r ∈ uIcc s t)) : Framed P r := by
  evt [h, h', hr]
  exact ordConnected_Icc.uIcc_subset h h' hr

/-! ## Reference interval -/

namespace Rack
open scoped EO
variable (p : Rack) (P : ℋ Fifth.Probe)
include p

lemma ok : Ev (film P).Ok :=
  p.index.mono fun h => (h (detAddr P)).mpr ⟨_, rfl⟩

lemma address : Ev (detAddr P ∈ board.gates) := (p.ok P).mono fun h => h.1

lemma film_flight : ∃ C : ℝ, 0 < C ∧ Ev ((film P).Flight C) :=
  p.spacing.cast_flight (p.ok P)

lemma print_window : Ev (printTime false ∈ Ioo 0 (Δ - 1)) := by
  obtain ⟨_, _, h⟩ := p.ink
  exact h.mono fun g => g.window false

lemma late (c : ℝ) : Ev (c < probeEnd) := by
  evt [p.print_window, probeLag_large (c + Δ - u)] with w h
  unfold probeEnd
  linarith only [h, w.2]

lemma limit_bounds : ∃ c : ℝ, 0 < c ∧ Ev (limitTime P - u ∈ Icc c design.B) := by
  obtain ⟨C, pos, f⟩ := p.film_flight P
  have invpos : 0 < C⁻¹ := inv_pos.mpr pos
  refine ⟨_, invpos, ?_⟩
  evt [f]
  rw [← film_time P]
  have h := f.exit (levN 50)
  have finish : (film P).finish ≤ (film P).u + design.B :=
    (f.knot.escape f.unit (by rw [← f.launch]; simp [event])).2
  refine ⟨le_sub_iff_add_le'.mpr h.start, sub_le_iff_le_add'.mpr ?_⟩
  exact (le_of_add_le_of_nonneg_left h.finish invpos.le).trans finish

lemma limit_after : Ev (u < limitTime P) := by
  obtain ⟨c, pos, h⟩ := p.limit_bounds P
  exact h.mono fun hx => sub_pos.mp (pos.trans_le hx.1)

lemma stop_bounds : Ev (probeEnd < probeStop P) ∧ probeStop P - probeEnd ≲ 1 ∧
    (1 : ℋ ℝ) ≲ probeStop P - probeEnd := by
  obtain ⟨c, pos, h⟩ := p.limit_bounds P
  suffices q : Ev (u < limitTime P) ∧ limitTime P - u ≲ 1 ∧ (1 : ℋ ℝ) ≲ limitTime P - u by
    simpa only [← Charts.gate, probeStop, sub_lt_sub_iff_right, sub_sub_sub_cancel_right] using! q
  exact ⟨p.limit_after P, by vdom [h], by vdom [h, pos]⟩

lemma earlier : Ev (t₀ < u) := by
  simpa only [← Charts.gate, sub_pos] using p.late 0

lemma launch_frame : Framed P t₀ := by
  evt [p.earlier, p.limit_after P] with h g
  exact ⟨by linarith only [Δ_pos], (h.trans g).le⟩

lemma gate_frame : Framed P u := by
  evt [p.launch_frame P, p.earlier, p.limit_after P] with h g e
  exact ⟨h.1.trans g.le, e.le⟩

lemma limit_frame : Framed P (limitTime P) :=
  (p.gate_frame P).mono fun h => ⟨h.1.trans h.2, le_rfl⟩

variable {P}

lemma here (ht : Framed P t) : Cast.Here (film P) t := by
  obtain ⟨C, pos, f⟩ := p.film_flight P
  refine ⟨p.ok P, ?_⟩
  evt [ht, f]
  apply (f.exit (levN 50)).has
  · exact ht.2.trans (le_add_of_nonneg_right (by positivity))
  · exact fun h => (not_stem P h).elim

lemma work50 (ht : Framed P t) : Ev ((film P).pt t ∈ work 50) := by
  obtain ⟨_, _, f⟩ := p.film_flight P
  evt [ht, f]
  exact ((f.exit (levN 50)).work_iff t).mpr ht.2

lemma bias : probeEnd - (Ep.s-1/2)*j*Real.log K.val ≲ 1 := by
  have h : Ev (j / κ * Real.log K.val - mark probeLag ∈ Icc 0 Δ) :=
    Ev.all fun {_} => ⟨sub_nonneg.mpr probeLag_bound.2, by linarith only [probeLag_bound.1]⟩
  rw [show (Ep.s-1/2)*j = j / κ by unfold Ep.s; ring]
  unfold probeEnd
  vdom [h, p.print_window]

lemma frame_cost (ht : Framed P t) : K.g.Dom t 1 := by
  have b := p.bias
  simp only [← Charts.gate] at b
  have k : K.g.Dom t₀ 1 := by vdom [b, K.log_mag]
  obtain ⟨_, _, h⟩ := p.limit_bounds P
  unfold Framed frame at ht
  vdom [ht, k, h]

/-- Choice of probe lag makes launch depth comparable to K⁻ʲ. -/
lemma ratio_values : Ev (0 < Target.ratio) ∧ Target.ratio ≲ 1 ∧ (1 : ℋ ℝ) ≲ Target.ratio := by
  have e [Cur] : Target.ratio = Real.exp (-κ * (probeEnd - (Ep.s-1/2)*j*Real.log K.val)) := by
    unfold ratio Wedge.depth Ep.s
    rw [p.κ_eq, Real.rpow_def_of_pos K.pos, ← Real.exp_add, ← Charts.gate]
    congr 1
    field_simp [κ_pos.ne']
    ring
  simp only [e]
  exact ⟨.all (Real.exp_pos _), exp_bd (by vdom [p.bias])⟩

lemma launch_depth : K.Mag (-j) (D u t₀) := by
  obtain ⟨pos, a, b⟩ := p.ratio_values
  unfold Target.ratio at *
  dominance! only [a, b, D_pos u t₀]

lemma earlier_depth {a : ℝ} (h : Ev (t - s ≤ a)) : D s t ≲ 1 := by
  have top : Ev (D s t ≤ Real.exp (κ * a)) := by
    evt [h]
    unfold D depth
    rw [p.κ_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h κ_pos.le)
  vdom [D_pos s t, top]

lemma depth_upper (ht : Framed P t) : D u t ≲ 1 := by
  obtain ⟨_, _, h⟩ := p.limit_bounds P
  apply p.earlier_depth (a := design.B)
  evt [ht, h]
  exact (sub_le_sub_right ht.2 _).trans h.2

lemma depth_lower (ht : Framed P t) : K.Lo (-j) (D u t) := by
  have b := p.earlier_depth (show Ev (t₀ - t ≤ 2 * Δ) from
    ht.mono fun f => by linarith only [f.1])
  have e : Ev (D u t * D t t₀ = D u t₀) := Ev.all fun {_} => depth_mul ..
  dominance only [b, e, p.launch_depth]

/-! ## Reference path -/

variable (P)

lemma unit_phase : Ev (freq (film P).z = 1) :=
  p.spacing.cast_unit (p.ok P)

lemma pitch_nominal : Lens.Tuneful (film P).z := by
  constructor <;> vdom [p.unit_phase P]

omit p in
lemma phase_eq [Cur] (P : Fifth.Probe) (t : ℝ) :
    phase P t = model.sample u u (film P).z t := by
  rw [← film_time P]
  rfl

omit p in
lemma phase_gate [Cur] (P : Fifth.Probe) :
    phase P u = model.read u u (film P).z := by
  rw [phase_eq, Zoom.sample, flow_self]

variable {P}

lemma sample_solve {z : ℋ (Phase 3)} (hz : Ev (freq z = 1)) (t : ℋ ℝ) :
    Ev (Flows (refFilm u) 0 u t (model.read u u z) ∧
      model.sample u u z t = refPath u u (model.read u u z) t) := by
  obtain ⟨_, hr⟩ := p.reg
  evt [p.moving u, p.model_charted, hz, hr] with m a hz h
  unfold refPath
  rw [← m]
  exact a.sample_flow (h.flows _ _ (freq_pos.mp (hz.symm ▸ one_pos))) _

lemma phase_solve (P : ℋ Fifth.Probe) (s t : ℋ ℝ) :
    Ev (Flows (refFilm u) 0 s t (phase P s) ∧
      refPath u s (phase P s) t = phase P t) := by
  have hz := p.unit_phase P
  evt [p.sample_solve hz s, p.sample_solve hz t] with f g
  rw [phase_eq, phase_eq, f.2, g.2]
  exact ⟨f.1.change g.1, f.1.flow_change g.1⟩

lemma restart (P : ℋ Fifth.Probe) (s t : ℋ ℝ) :
    Ev (refPath u s (phase P s) t = phase P t) := (p.phase_solve P s t).mono fun h => h.2

lemma phase_window (ht : Framed P t) : Windowed ordinary u t (phase P t) := by
  obtain ⟨C, pos, f⟩ := p.film_flight P
  have h : Ev (‖phase P t‖ ≤ C ∧ (phase P t).2 0 ≤ -C⁻¹) := by
    evt [(p.here ht).has, f] with g f
    obtain ⟨a, b⟩ := f.compact (plain P) g.finish
    exact ⟨a, b (g.gap (not_rule P))⟩
  exact ⟨⟨by vdom [h], by vdom [h, pos], by vdom [h, pos]⟩, p.depth_upper ht⟩

lemma strip (hs : Framed P s) (ht : Framed P t) : Strip u s t (phase P s) := by
  refine ⟨(p.phase_solve P s t).mono fun h => h.1, fun r hr => ?_⟩
  exact (p.phase_window (hs.between ht hr)).near (by vdom [p.restart P s r])

lemma gap_small (ht : Framed P t) :
    Ev (gap (station.H .inner) ((film P).pt t) ≤ design.δ) := by
  evt [(p.here ht).has] with g
  linarith only [g.gap (not_rule P), p.flat_room.tube.buffer]

/-- Non-axis lower bounds (better in deep shells)
and Eulerian momentum in the radial patch. -/
lemma reach (ht : Framed P t) :
    Ev (design.B⁻¹ ≤ ‖(phase P t).1‖ ∧
      (D u t ≤ design.B⁻¹ → design.B⁻¹ ≤ ‖X.tail (phase P t).1‖) ∧
      freq ((film P).pose t) ≤ design.B * (-((film P).pose t).2 0)) := by
  obtain ⟨_, _, f⟩ := p.film_flight P
  evt [(p.here ht).has, p.gap_small ht, p.rates_eq, f] with h g e f
  have eqn : model.b = rates := e
  unfold D
  rw [← eqn, ← film_time P]
  obtain ⟨a, _, b, d⟩ := (f.run (plain P)).bounds t h.finish
  exact ⟨a, b, (d g).2.1⟩

/-- Horizontal noncompression for the reference ray. -/
lemma transverse (ht : Framed P t) :
    Ev (∀ v : X 3, ‖v‖ ≤ design.B * ‖(response (refFilm u) u t (phase P u) (v, 0)).1‖) := by
  have near : Ev (dist (event (film P).u (film P).z) design.site ≤ design.gateRadius ∧
      dist (film P).z.2 design.fan ≤ design.gateRadius) := by
    obtain ⟨_, _, g⟩ := p.seated.specs
    have sm := cluster_cv.eventually (gt_mem_nhds p.flat_room.tube.radius)
    evt [p.ok P, g, sm] with h g sm
    refine ⟨?_, g.detector h.1 h.2⟩
    have seat : event u (film P).z = _ := (g.probe h.1).2
    rw [film_time, seat, ← site_eq]
    exact (g.near h.1).trans (le_of_lt sm)
  evt [p.room, p.model_charted, p.moving u, p.unit_phase P, near, (p.here ht).has,
    p.gap_small ht, p.phase_solve P u t] with b m e hz n ht' hg hf
  have flows := hf.1
  rw [← e] at flows ⊢
  intro v
  rw [← model_spatial model m flows, phase_gate, ← film_time P]
  exact b.wide.spatial _ _ hz n.1 n.2 _ ht'.finish hg v

/-! ## Clearance -/

omit p in
lemma dil_short (h : Same s t) {y : ℋ (X 3)} (bd : y ≲ 1) :
    Same (Wedge.dil rates (D s t) y) y := by
  obtain ⟨z, hz⟩ := bd.exists_cv
  have c : Cv (t-s) 0 := cv_zero_iff.mpr (by vdom [h])
  have a : ContDiffAt ℝ 1 (fun w : ℝ × X 3 => Wedge.dil rates (D 0 w.1) w.2) (0, z) := by
    unfold D Wedge.dil
    simp only [depth_rpow]
    fun_prop
  have m : Wedge.dil rates (D s t) y - y ≲ ‖t - s‖ := by
    have c₀ : Cv 0 (0 : ℝ) := cv_const
    simpa [D, depth] using dom_post_cv a (c.prodMk_nhds hz) (c₀.prodMk_nhds hz)
  vdom [m, h]

variable {x : ℋ (X 4)}

/-- Comoving position of an aligned point, using time t for unscaling.
Tolerates small time errors; adjust them in `mimic`. -/
abbrev readAt (t : ℝ) (x : X 4) := Wedge.dil rates (D u t)⁻¹ (rel x)

/-- Wedge inclusion: the inner boundary doesn't cut off our ray.
Uses angular spread in the deep case to place the ray
below that boundary. No knowledge of actual time needed. -/
lemma within (ht : Framed P t) (hw : Ev (chart x ∈ work 60))
    (hy : Same (readAt t x) (phase P t).1) : Ev (chart x ∈ wedge 60) := by
  have dp := D_pos u t
  by_cases hd : (1 : ℋ ℝ) ≲ D u t
  · -- Not deep: outside the patch altogether
    have lo : (1 : ℋ ℝ) ≲ ‖readAt t x‖ := by
      vdom [p.Bbig, (p.reach ht).mono fun h => h.1, hy]
    have cost : readAt t x ≲ ‖rel x‖ :=
      (p.magnify dp (p.depth_upper ht) Dom.self_norm).trans (by dominance only [hd, dp])
    have l : (1 : ℋ ℝ) ≲ ‖rel x‖ := by dominance only [cost, lo]
    have hh : Ev (rimPatch ≤ ‖rel x‖) := by
      vdom [l, cv_zero_iff.mp p.wedge.patchCv]
    obtain ⟨_, hg⟩ := p.wedge.geom
    evt [hh, hw, hg]
    have lev := hg.level 60 (levN 60)
    refine (lev.wedge_mem _).mpr ⟨(lev.full _).mp hw, ?_⟩
    rw [hg.left]
    exact fun h => (hh.not_gt h).elim
  -- Deep: well below the barrier by the angular lower bound
  have sm : Ev (D u t ≤ design.B⁻¹) := by vdom [hd, p.Bbig]
  have tl : Ev (design.B⁻¹ ≤ ‖X.tail (phase P t).1‖) := by
    evt [p.reach ht, sm] with h sm
    exact h.2.1 sm
  have close : Same (X.tail (readAt t x)) (X.tail (phase P t).1) := by
    vdom! [hy, dist_split (readAt t x) (phase P t).1]
  have rho_gap : D u t ≲ rho rates (X.tail (rel x)) := by
    rw [p.good.weights.dom_rho dp]
    simp only [← tail_dil]
    vdom! [tl, close, p.Bbig]
  have b : (D u t)⁻¹ * rel x 0 ≲ 1 := by
    simp only [← dil_first rates]
    vdom! [hy, (p.phase_window ht).top]
  obtain ⟨L, h⟩ : rel x 0 ≲ rho rates (X.tail (rel x)) := by dominance only [rho_gap, b, dp]
  apply below p.toDesk hw (L := L)
  evt [h, p.left x] with h left
  rw [left]
  rw [abs_of_nonneg (p.good.weights.rho_nonneg _)] at h
  exact (le_abs_self _).trans h

lemma mimic (ht : Framed P t) (tm : Same (x 0) t)
    (hy : Same (readAt t x) (phase P t).1) :
    Mimic (film P) t (chartInv (chart x)) := by
  have eq : Ev (X.tail (uncom focus rates (film P).u (chartInv (chart x))) =
      Wedge.dil rates (D (x 0) t) (readAt t x)) := by
    evt [p.left x] with h
    rw [h, film_time, tail_uncom]
    simp only [readAt, D, depth_inv, rel]
    rw [dil_dil (depth_pos ..).le (depth_pos ..).le, depth_mul]
  refine ⟨p.here ht, by vdom! [p.left x, tm], ?_⟩
  have bd : readAt t x ≲ 1 := by vdom [hy, (p.phase_window ht).top]
  vdom! [hy, dil_short tm bd, eq]

variable {Y : ℋ (Phase 3)}

lemma read_ball (ht : Framed P t) (hy : Same Y (phase P t))
    (b : K.Bd (-2 * j) (x - imageOf u t Y)) :
    Same (x 0) t ∧ Same (readAt t x) (phase P t).1 := by
  let w : ℋ (X 4) := imageOf u t Y
  change K.Bd _ (x - w) at b
  have e : Ev (w 0 = t ∧ readAt t w = Y.1) := by
    evt []
    simp [w, imageOf, readAt, com, event, rel, D, dil_inv_dil (depth_pos ..)]
  have hz : K.Bd (-j) (readAt t x - readAt t w) := by
    simp only [readAt, ← dil_sub, rel, sub_sub_sub_cancel_right]
    have hv : K.Bd (-2 * j) (X.tail x - X.tail w) := by vdom! [b, dist_split x w]
    exact .of_dom ((p.magnify (D_pos u t) (p.depth_upper ht).of_ordinary hv.dom).trans
      (by dominance only [p.depth_lower ht, D_pos u t]))
  have jp : 0 < j := Epoch.tiny_pos _
  exact ⟨by vdom! [b, e, jp], by vdom! [hz, hy, e, jp]⟩

/-- Desingularized reference pose in Eulerian coordinates. -/
abbrev reference [Cur] (P : Fifth.Probe) (t : ℝ) := Ray.dil (D u t) ((film P).pose t)

lemma ref_eq (P : ℋ Fifth.Probe) (t : ℋ ℝ) :
    Ev (reference P t = view model u t (phase P t)) := by
  evt [p.model_charted] with h
  unfold reference view
  rw [← film_time P]
  exact congrArg _ (h.emit_read ..).symm

variable [Ladder]

lemma view_ref (ht : Framed P t) (hy : Same Y (phase P t)) :
    Same (view active u t Y) (reference P t) := by
  vdom [p.view_same (p.phase_window ht) hy, p.ref_eq P t]

lemma near_event (ht : Framed P t) (hy : Same Y (phase P t)) :
    Close (event t (view active u t Y)) ((film P).pt t) := by
  change Close _ (event t (reference P t))
  obtain ⟨_, _, sm, b⟩ := allowance (p.view_ref ht hy)
  vdom [Lens.event_gap b t, sm]

structure ClearSpot (x : ℋ (X 4)) : Prop where
  work51 : Ev (x ∈ work 51)
  regular : Clearance.Regular x
  sharp : Gap g0 gHost x (K.val ^ (-80 * theta))

/-- Clearance around the nominal path. In addition to power-small
comoving perturbations we allow K^(-2j)-scale perturbations
*after* returning to aligned coordinates. -/
lemma clear_ball (ht : Framed P t) (hy : Same Y (phase P t))
    (b : K.Bd (-2 * j) (x - imageOf u t Y)) :
    ClearSpot (chart x) := by
  have e : Ev (event t (view active u t Y) = chart (imageOf u t Y)) :=
    p.active_charted.mono fun g => g.event_emit ..
  have gap : Close (chart x) ((film P).pt t) := by
    vdom [e, p.near_event ht hy, p.lip x (imageOf u t Y), b]
  have w : Ev (chart x ∈ work 51) :=
    p.work_near (levN 50) (levN 51) (by norm_num) (p.work50 ht) (by vdom [gap])
  have w' := work_larger w (show (51 : ℝ) ≤ 60 by norm_num)
  have q : Quiet (chart x) := Quiet.near (quiet_probe p.toDesk (p.here ht)) gap
  obtain ⟨tm, pos⟩ := p.read_ball ht hy b
  have h := Clear.of_probe p.toDesk q (p.mimic ht tm pos)
  exact ⟨w, regular p.toDesk w' (.inl h), h.sharp p.toDesk (p.within ht w' pos)⟩

lemma clear_image (ht : Framed P t) (h : Same Y (phase P t)) :
    ClearSpot (chart (imageOf u t Y)) :=
  p.clear_ball ht h (by simp only [sub_self]; dominance only)

lemma tint (ht : Framed P t) (h : Same Y (phase P t)) :
    Tint u t Y := by
  have f := p.clear_image ht h
  refine ⟨p.aligned_glass f.regular, ?_⟩
  have d := p.ground_gap f.sharp
  refine (d.lower (by have := big_cut; enat_omega)).mono ?_
  unfold sep
  dominance only [p.depth_lower ht]

/-- Stability along the ray, even switching to the actual metric.
Two-point version, with power-small perturbations. -/
lemma carry (hs : Framed P s) (ht : Framed P t) (h : Same Y (phase P s)) :
    Transfer u s t (phase P s) Y := by
  have span : K.g.Dom (t - s) 1 := by vdom [p.frame_cost hs, p.frame_cost ht]
  refine (p.strip hs ht).transfer p.toBooth span h ?_
  intro r hr Z hz
  exact p.tint (hs.between ht hr) (by vdom [hz, p.restart P s r])

end Rack

/-! ## Detector data and transfer -/

section
omit [Epoch]

variable {z Z : ℋ (Phase 3)} {r : ℋ ℝ}

lemma freq_pair (h : ordinary.Mates r z Z) : ordinary.Mates r (freq z) (freq Z) :=
  ⟨h.snd.left.len, h.snd.right.len, h.snd.diff.len_sub_len⟩

abbrev Audible (z : ℋ (Phase 3)) := (1 : ℋ ℝ) ≲ freq z

lemma dir_pair (h : ordinary.Mates r z Z) (a : Audible z) (b : Audible Z) :
    ordinary.Mates r (dir z) (dir Z) :=
  h.fst.prod (((freq_pair h).inv a b).smul h.snd)

lemma audible (small : Cv r 0) (h : ordinary.Mates r z Z) (a : Audible Z) : Audible z := by
  vdom [cv_zero_iff.mp small, (freq_pair h).diff, a]

lemma Audible.pos (a : Audible z) : Ev (0 < freq z) := by
  vdom [a, show Ev (0 ≤ freq z) from Ev.all fun {_} => len_nonneg _]

end

section
variable [Cur] (P : Fifth.Probe)

-- Actual and nominal detector phases before normalizing.

abbrev socket := sillAt (detAddr P) 0
abbrev tone := (socket P).center ghost
abbrev tuning := (seat (detAddr P)).center ghost

lemma tune : dir (tone P) = detector P := congrArg _ (Sill.center_shift ..)

end

namespace Rack
variable (p : Rack) (P : ℋ Fifth.Probe)
include p

lemma listen : Audible (tuning P) := by
  obtain ⟨C, pos, h⟩ := p.seated.specs
  have hh : Ev (freq (tuning P) ∈ Icc C⁻¹ C) := by
    evt [p.address P, h] with a h
    exact h.freq_probe a
  vdom [hh, pos]

lemma tone_pair : ordinary.Mates (H.val ^ (-0.4 : ℝ)) (tone P) (tuning P) := by
  let η : ℋ ℝ := H.val ^ (-0.4 : ℝ)
  let := p.gates
  have a := p.address P
  have g : η ≲ 1 := by unfold η; dominance only
  have pos : ordinary.Mates η (socket P).x (seat (detAddr P)).x := by
    refine Mates.of_right (p.seated.center_cv a).dom ?_ g
    have e := GateBases.center 0 a
    simp only [mark_zero, X.cons_zero_zero, add_zero] at e
    unfold η
    dominance! only [e]
  have mat : ordinary.Mates η (socket P).coframe (seat (detAddr P)).A := by
    obtain ⟨_, h, -⟩ := p.seated.coframe_cv a
    refine Mates.of_right h.dom ?_ g
    unfold η
    dominance! only [GateBases.coframe 0 a]
  exact pos.tail.prod (mat.tp.mv (.std ghost.cov)).tail

lemma hear : Audible (tone P) :=
  audible (cv_zero_iff.mpr (by dominance only)) (p.tone_pair P) (p.listen P)

lemma match_detector : Same (detector P) (film P).z ∧ (film P).z ≲ 1 := by
  have h := dir_pair (p.tone_pair P) (p.hear P) (p.listen P)
  refine ⟨?_, h.right⟩
  simp only [← tune]
  change Same (dir (tone P)) (dir (tuning P))
  dominance only [h.diff]

lemma detector_at : Ev (event u (detector P) = (socket P).x ∧ (socket P).Normal g0I) := by
  let := p.gates
  have a := p.address P
  evt [GateBases.time 0 a, (GateBases.base 0 a).solid.normal] with e n
  refine ⟨?_, n⟩
  rw [← tune]
  have tm : (socket P).x 0 = u := by simpa only [mark_zero, add_zero] using! e
  change X.cons u (X.tail (socket P).x) = _
  rw [← tm]
  simp

variable [Ladder]

lemma same_end : Same (endState P) (phase P u) := by
  simp only [phase_gate]
  exact p.read_same u (p.match_detector P).1 (p.match_detector P).2

variable {P}

lemma transfer_gate (ht : Framed P t) : Transfer u u t (phase P u) (endState P) :=
  p.carry (p.gate_frame P) ht (p.same_end P)

/-- Actual path matches the reference to power-small errors
in comoving variables. -/
lemma ride_same (ht : Framed P t) : Same (ride P t) (phase P t) := by
  simp only [ride_eq]
  vdom [p.restart P u t, (p.transfer_gate ht).point]

lemma transfer (hs : Framed P s) (ht : Framed P t) : Transfer u s t (phase P s) (ride P s) :=
  p.carry hs ht (p.ride_same hs)

lemma ride_window (ht : Framed P t) : Windowed ordinary u t (ride P t) :=
  (p.phase_window ht).near (by vdom [p.ride_same ht])

/-! ## Pitch -/

variable (P)

omit p [Ladder] in
lemma pitch_spec [Cur] (P : Fifth.Probe) :
    pitch P = P.freq K.val * D u t₀ / (-(ride P t₀).2 0) := by
  have e : (atTime P 0).2 0 = (D u t₀)⁻¹ * (ride P t₀).2 0 := by
    unfold atTime
    rw [zero_add]
    exact dil_first ..
  rw [pitch, e, ← mul_neg, div_mul_eq_div_div, div_inv_eq_mul]

omit p [Ladder] in
lemma band : Ev (P.freq K.val ∈ Icc (0.98 : ℝ) 1.02) :=
  Ev.all fun {_} => P.freq_mem K.one_lt.le

omit p [Ladder] in
lemma freq_unit : P.freq K.val ≲ 1 ∧ (1 : ℋ ℝ) ≲ P.freq K.val := by
  constructor <;> vdom [band P]

lemma pitch_pos : Ev (0 < pitch P) := by
  evt [(p.ride_window (p.launch_frame P)).neg, band P, D_pos u t₀] with h w dp
  rw [pitch_spec]
  exact div_pos (mul_pos ((by norm_num : (0 : ℝ) < 0.98).trans_le w.1) dp) (neg_pos.mpr h)

lemma pitch_unit : pitch P ≲ D u t₀ ∧ D u t₀ ≲ pitch P := by
  have w := p.ride_window (p.launch_frame P)
  simp only [pitch_spec]
  have hi : (ride P t₀).2 0 ≲ 1 := by vdom [w.top]
  obtain ⟨f, g⟩ := freq_unit P
  constructor <;> dominance only [f, g, w.lo, w.neg, hi]

lemma pitch_mag : K.Mag (-j) (pitch P) := by
  dominance only [p.launch_depth, (p.pitch_unit P).1, (p.pitch_unit P).2]

lemma full_pos : Ev (0 < pitchFull P) :=
  (p.pitch_pos P).mono fun h => mul_pos (Real.rpow_pos_of_pos K.pos q) h

lemma full_mag : K.Mag (q - j) (pitchFull P) := by
  unfold pitchFull
  dominance only [p.pitch_mag P]

end Rack

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe
