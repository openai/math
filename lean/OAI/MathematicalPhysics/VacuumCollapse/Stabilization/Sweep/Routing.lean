module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Outbound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep.Wrap
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Scan.Slice
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.FlatJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# The layout geometry

We check the buffers needed for the working portions of the packets
(e.g., when a change of chart must be available), and verify the clash
conditions between beams.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter
open SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Beam
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "P4" => V 4

section
/-!
## Buffers for the expanding chart

Geometric estimates on a single track, including which radius / which time
the tube packets can occupy on either side of the chart change.
-/

def ctr (l : Lane) (x : P4) : P4 := l.z (x 0)

def ctrP (d : BeamPath) (y : P4) : P4 := d.center (y 0)

def depth (x : P4) : ℝ := radF (sp x)

theorem continuous_depth : Continuous depth :=
  continuous_radF.comp continuous_sp

def Inside (a : ℝ) (y : P4) : Prop :=
  y ∈ domD ∧ a < depth (toF y)

theorem inside_iff {a : ℝ} {x : P4} : Inside a (ofF x) ↔ a < depth x := by
  simp [Inside, ofF_mem]

theorem inside_scale {a : ℝ} {y : P4} (h : Inside a y) (t : ℝ) :
    Inside a (Real.exp t • y) := by
  obtain ⟨x, rfl⟩ : ∃ x, ofF x = y := ⟨_, ofF_toF h.1⟩
  rw [← ofF_shift, inside_iff, depth, sp_add, sp_tx, add_zero]
  exact inside_iff.mp h

theorem isOpen_inside (a : ℝ) : IsOpen {y | Inside a y} :=
  isOpen_iff_mem_nhds.mpr fun _ h => inter_mem (isOpen_domD.mem_nhds h.1)
    ((continuous_depth.continuousAt.comp (contDiffAt_toF h.1).continuousAt)
      (lt_mem_nhds h.2))

theorem depth_norm {x : P4} (h : 0.126 ≤ depth x) : ‖sp x‖ ≤ 1 / 4 :=
  (norm_le_rad _).trans (((le_radF_iff (by norm_num) (by norm_num)).mp h).trans
    (by norm_num [rflip]))

theorem depth_tor {x : P4} (h : 0.126 ≤ depth x) : torRadF (sp x) = depth x :=
  torRadF_eq (mem_cube.mpr ((depth_norm h).trans (by norm_num)))

section
open SmoothBranching.Extensions
variable {a b' : ℝ} {x y : Hy P4}

theorem depth_near (hb : 0 < b') (hb' : b' ≤ 0.175) (ha : a < b')
    (hx : Ev (b' ≤ depth x)) (hy : dist y x ≺ 1) :
    Ev (a < depth y) := by
  obtain ⟨δ, hδ, near⟩ := Scan.near_inner hb hb' ha
  filter_upwards [hx, show Ev (dist y x < δ) by ugrow [hy, hδ]]
    with i hx hy using near hx hy

theorem inside_near (hb : 0 < b') (hb' : b' ≤ 0.175) (ha : a < b')
    (hx : Ev (b' ≤ depth x)) (hy : dist y (ofF x) ≺ rad (ofF x)) :
    Ev (Inside a y) := by
  let K := (ofF ∘ tx 0) '' {x | b' ≤ radF x}
  have compact : IsCompact K := (isCompact_le_radF hb hb').image
    (contDiff_ofF.continuous.comp (continuous_const.tx continuous_id))
  have sub : K ⊆ {y | Inside a y} := by
    rintro _ ⟨z, hz, rfl⟩
    exact inside_iff.mpr (by rw [depth, sp_tx]; exact ha.trans_le hz)
  obtain ⟨δ, hδ, near⟩ := compact.exists_thickening_subset_open (isOpen_inside a) sub
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuousOn continuous_rad.continuousOn
  have mem : Ev (Real.exp (-x 0) • ofF x ∈ K) := by
    filter_upwards [hx] with i hx
    refine ⟨_, hx, ?_⟩
    rw [Function.comp_apply, ← ofF_shift]
    congr 1
    nth_rw 2 [← tx_sp x]
    rw [← tx_add, add_zero, add_neg_cancel]
  have h : Ev (|Real.exp (-x 0) * rad (ofF x)| ≤ C) := by
    filter_upwards [mem] with i mem
    simpa only [Real.norm_eq_abs, rad_smul, Real.abs_exp] using hC _ mem
  filter_upwards [mem, show Ev (Real.exp (-x 0) * dist y (ofF x) < δ) by ugrow [hy, hδ, h]]
    with i m lt
  have hy' : Inside a (Real.exp (-x 0) • y) :=
    near (Metric.mem_thickening_iff.mpr ⟨_, m, by simpa [dist_smul₀]⟩)
  simpa [smul_smul, ← Real.exp_add] using inside_scale hy' (x 0)

end

section
variable {E : Type*} [PseudoMetricSpace E]

theorem dpos (x y : Hy E) : Ev (0 ≤ dist x y) := .of_forall dist_nonneg

theorem triangle (x y z : Hy E) :
    Ev (0 ≤ dist x z ∧ dist x z ≤ dist x y + dist y z ∧ dist z y = dist y z ∧
      dist y x = dist x y ∧ dist z x = dist x z) :=
  .of_forall ⟨dist_nonneg, dist_triangle .., dist_comm .., dist_comm .., dist_comm ..⟩

end

theorem time_dist (x y : Hy P4) : x 0 - y 0 ≲ dist x y := by
  have h : Ev (|x 0 - y 0| ≤ dist x y) :=
    .of_forall (by intro; rw [dist_eq_norm]; exact norm_le_pi_norm (x - y) 0)
  ugrow [h]

variable [Zoom] [Zoom.Early]
variable {p : Hy ℕ} {g : Hy Fabric} {B : Hy BackgroundE} {avoid : Hy (Set P4)}
  {l : Hy Lane} {d : Hy BeamPath} {x y : Hy P4} {t : Hy ℝ}

theorem z_lip {s : Hy ℝ} (h : Base B l)
    (ht : Ev (t ∈ l.interval)) (hs : Ev (s ∈ l.interval)) :
    dist (l.z t) (l.z s) ≲[subp] t - s := by
  have hl := segment_lipschitz (x := t) (y := s) fun a ha => h.z
    (show Ev (a ∈ l.interval) from ((ht.and hs).and ha).mono fun e =>
      (convex_Ioo ..).segment_subset e.1.1 e.1.2 e.2) 1
  simp only [← dist_eq_norm, Real.dist_eq] at hl
  ugrow [hl]

omit [Zoom] [Zoom.Early] in
theorem depth_lip (hx : Ev (0.126 ≤ depth x)) (hy : Ev (0.126 ≤ depth y)) :
    depth x - depth y ≲ dist x y := by
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_le_radF (a := 0.126) (by norm_num) (by norm_num))
    (contDiff_radF.of_le (by decide)).locallyLipschitz.locallyLipschitzOn
  have h : Ev (|depth x - depth y| ≤ C * dist x y) := (hx.and hy).mono fun e =>
    (hC.dist_le_mul _ e.1 _ e.2).trans (mul_le_mul_of_nonneg_left (dist_sp_le ..) C.coe_nonneg)
  ugrow [h]

omit [Zoom.Early] in
theorem tube_dist (hx : Ev (x ∈ l.tube r)) :
    dist x (ctr l x) ≲ r ^ (0.36 : ℝ) :=
  .of_le (dpos ..) (hx.mono fun hx => hx.2.le)

omit [Zoom.Early] in
theorem road_dist (hy : Ev (y ∈ d.tube (width r))) :
    dist y (ctrP d y) ≲ width r * rad (ctrP d y) :=
  .of_le (dpos ..) (hy.mono fun hy => hy.2.le)

theorem road_close (hy : Ev (y ∈ d.tube (width r))) :
    dist y (ctrP d y) ≺ rad (ctrP d y) := by
  have h : Ev (0 < width r * rad (ctrP d y)) :=
    hy.mono fun hy => dist_nonneg.trans_lt hy.2
  ugrow [h, road_dist hy, width_pitch]

theorem road_rad (hy : Ev (y ∈ d.tube (width r))) :
    rad y ≐ rad (ctrP d y) := (rad_cmp (road_close hy)).2

theorem road_X (hy : Ev (y ∈ d.tube (width r))) :
    Ev (y ∈ X) := (rad_cmp (road_close hy)).1

namespace Track

variable (h : Track p g B avoid l d)
include h

omit [Zoom.Early] in
theorem center_hall (ht : Ev (t ∈ l.interval)) : Ev (0.1261 ≤ depth (l.z t)) :=
  (h.progress.and ht).mono fun e => e.1.hall _ e.2

theorem tube_hall (hx : Ev (x ∈ l.tube r)) : Ev (0.126 < depth x) :=
  depth_near (by norm_num) (by norm_num) (by norm_num) (h.center_hall (hx.mono And.left))
    (show dist x (ctr l x) ≺ 1 by ugrow [tube_dist hx, pitch])

theorem hall_sub : Ev (l.tube r ⊆ hall) :=
  ev_forall.mpr fun _ => ev_imp.mpr h.tube_hall

theorem tor (hx : Ev (x ∈ l.tube r)) : Ev (torRadF (sp x) = depth x) :=
  (h.tube_hall hx).mono fun h => depth_tor h.le

omit [Zoom.Early] in
theorem to_physical (hx : Ev (x ∈ l.tube r)) : Ev (ofF x ∈ d.tube (width r)) :=
  (h.chart.mapsTo.and hx).mono fun e => e.1 e.2

theorem ofF_zero (hx : Ev (x ∈ l.tube r)) : Ev (ofF x 0 = Real.exp (x 0)) :=
  (h.tube_hall hx).mono fun h => ofF_time h.le

theorem center (ht : Ev (t ∈ l.interval)) : Ev (ofF (l.z t) = d.center (Real.exp t)) := by
  filter_upwards [h.chart.center, h.ofF_zero (h.base.mem ht), h.base.ray, ht]
    with i hc he hr ht
  rw [(hr _ ht).time] at he
  exact (he ▸ (hc _ ht)).symm

theorem compare (ht : Ev (x 0 ∈ l.interval)) (hx : Ev (0.126 ≤ depth x)) :
    dist (ofF x) (ctrP d (ofF x)) ≐ dist x (ctr l x) * rad (ctrP d (ofF x)) := by
  obtain ⟨C, D, cmp⟩ := Scan.compare_ofF
  have hcmp : Ev (
      dist (ofF x) (ctrP d (ofF x)) ≤ C * dist x (ctr l x) * rad (ctrP d (ofF x)) ∧
      dist x (ctr l x) * rad (ctrP d (ofF x)) ≤ D * dist (ofF x) (ctrP d (ofF x))) := by
    filter_upwards [ht, hx, h.base.ray, h.center ht, h.center_hall ht]
      with i ht hx hr he hc
    rw [ctrP, ofF_time hx, ← he]
    exact cmp ((by norm_num : (0.126 : ℝ) ≤ 0.1261).trans hc) hx (hr _ ht).time.symm
  have hp : Ev (0 ≤ dist x (ctr l x) * rad (ctrP d (ofF x))) :=
    .of_forall (mul_nonneg dist_nonneg (rad_nonneg _))
  ugrow [hcmp, dpos (ofF x) (ctrP d (ofF x)), hp]

theorem compare_tube (hx : Ev (x ∈ l.tube r)) :
    dist (ofF x) (ctrP d (ofF x)) ≐ dist x (ctr l x) * rad (ctrP d (ofF x)) :=
  h.compare (hx.mono And.left) ((h.tube_hall hx).mono le_of_lt)

theorem radius (hy : Ev (y ∈ d.tube (width r))) :
    rad y ≐[subp] 1 + |y 0| :=
  by
    have h0 := road_rad hy
    unfold ctrP at h0
    ugrow [h0, h.physical.radius (hy.mono And.left)]

theorem gate (hx : Ev (0.1275 ≤ depth x)) (hy : Ev (ofF x ∈ d.tube (width r))) :
    Ev (l.gate₂ < x 0) := by
  have hc : Ev (Inside 0.127 (ctrP d (ofF x))) := by
    apply inside_near (by norm_num) (by norm_num) (by norm_num) hx
    have hd : Ev (dist (ctrP d (ofF x)) (ofF x) = dist (ofF x) (ctrP d (ofF x))) :=
      .of_forall (dist_comm ..)
    ugrow [hd, road_close hy, road_rad hy]
  filter_upwards [hx, hy, hc, h.progress] with i hx hy hc hp
  by_contra! hle
  have le : ofF x 0 ≤ Real.exp l.gate₂ := by
    rw [ofF_time (le_trans (by norm_num) hx)]
    exact Real.exp_le_exp.mpr hle
  exact hp.incoming _ hy.1 le _ hc.2.le (ofF_toF hc.1).symm

theorem tube_gate (hx : Ev (x ∈ l.tube r)) (hr : Ev (0.1275 ≤ torRadF (sp x))) :
    Ev (l.gate₂ < x 0) :=
  h.gate ((hr.and (h.tor hx)).mono fun e => e.1.trans e.2.le) (h.to_physical hx)

theorem event_zero : Ev (l.z l.event 0 = l.event) :=
  (h.base.ray.and h.base.event_mem).mono fun e => (e.1 _ e.2).time

omit [Zoom.Early] in
theorem event_deep : Ev (0.14 ≤ depth (l.z l.event)) :=
  h.progress.mono Progress.event

theorem near_time (ht : t - l.event ≺[subp] 1) :
    Ev (t ∈ l.interval ∧ t < T) := by
  have lo : Ev (0 < l.gate₂ - l.gate₁ ∧ l.gate₂ - l.gate₁ < l.event - l.lo) :=
    h.base.order.mono fun ⟨a, b, c, d⟩ => ⟨sub_pos.mpr b, sub_lt_sub (c.trans d) a⟩
  have hh : Ev (l.lo < t ∧ t < T) := by
    have m : Ev (|t - l.event| < l.gate₂ - l.gate₁ ∧ t < T) := by
      ugrow [lo, h.base.gap, ht, h.base.event, mac_subp, T_tick]
    exact (lo.and m).mono fun ⟨⟨_, a⟩, b, c⟩ => ⟨by linarith only [(abs_lt.mp b).1, a], c⟩
  exact (hh.and h.base.times).mono fun ⟨⟨a, b⟩, _, _, _, _, _, c, d⟩ =>
    ⟨⟨a, (b.trans c).trans d⟩, b⟩

theorem event_ball (hx : Ev (dist x (l.z l.event) < r ^ (0.45 : ℝ))) :
    Ev (x ∈ l.tube r ∧ l.gate₂ < x 0 ∧ x 0 < T ∧ 0.138 < depth x ∧
      dist x (ctr l x) < r ^ (0.44 : ℝ)) := by
  have hd := dpos x (l.z l.event)
  have ht : x 0 - l.event ≲[subp] r ^ (0.45 : ℝ) := by
    have e : Ev (x 0 - l.event = x 0 - l.z l.event 0) := h.event_zero.mono fun e => by rw [e]
    ugrow [hx, hd, time_dist x (l.z l.event), e]
  have hi := h.near_time (t := x 0) (by ugrow [pitch, ht])
  have hdist : Ev (dist x (ctr l x) < r ^ (0.44 : ℝ)) := by
    unfold ctr
    ugrow [pitch, ht, z_lip h.base (hi.mono And.left) h.base.event_mem,
      triangle x (l.z l.event) (l.z (x 0)), hx, hd]
  have tube : Ev (x ∈ l.tube r) := by
    have g : Ev (dist x (ctr l x) < r ^ (0.36 : ℝ)) := by ugrow [hdist, pitch]
    exact (hi.mono And.left).and g
  have depth' : Ev (0.138 < depth x) :=
    depth_near (by norm_num) (by norm_num) (by norm_num) h.event_deep
      (by ugrow [hx, hd, pitch])
  have gate' := h.gate (depth'.mono fun h => le_trans (by norm_num) h.le) (h.to_physical tube)
  exact tube.and (gate'.and ((hi.mono And.right).and (depth'.and hdist)))

/-- Return map on a slightly narrower part of the physical tube. -/
theorem project (hy : Ev (y ∈ d.tube (r ^ (0.38 : ℝ))))
    (ht : Ev (t ∈ l.interval)) (he : Ev (y 0 = Real.exp t)) :
    Ev (y ∈ domD ∧ toF y 0 = t ∧ toF y ∈ l.tube r) := by
  have yw : Ev (y ∈ d.tube (width r)) :=
    ((show Ev (r ^ (0.38 : ℝ) ≤ width r) by unfold width; ugrow [pitch]).and hy).mono
      fun e => tube_mono _ e.1 e.2
  have hc : Ev (ofF (l.z t) = ctrP d y) := ((h.center ht).and he).mono fun e =>
    by rw [ctrP, e.2, e.1]
  have inside : Ev (Inside 0.126 y) := by
    apply inside_near (by norm_num) (by norm_num) (by norm_num) (h.center_hall ht)
    have e : Ev (rad (ofF (l.z t)) = rad (ctrP d y) ∧
        dist y (ofF (l.z t)) = dist y (ctrP d y)) := hc.mono fun e => by simp [e]
    ugrow [road_close yw, e]
  have time : Ev (toF y 0 = t) := by
    filter_upwards [inside, he] with i ins he
    apply Real.exp_injective
    rwa [← ofF_time ins.2.le, ofF_toF ins.1]
  have hm : Ev (toF y 0 ∈ l.interval) := (ht.and time).mono fun e => e.2.symm ▸ e.1
  have cmp := h.compare hm (inside.mono fun e => e.2.le)
  have dist' : Ev (dist (toF y) (ctr l (toF y)) < r ^ (0.36 : ℝ)) := by
    have d' : Ev (dist (ofF (toF y)) (ctrP d (ofF (toF y))) <
        r ^ (0.38 : ℝ) * rad (ctrP d (ofF (toF y)))) := (hy.and inside).mono fun e => by
      rw [ofF_toF e.2.1]
      exact e.1.2
    ugrow [pitch, cmp, d', dpos (ofF (toF y)) (ctrP d (ofF (toF y)))]
  exact (inside.mono And.left).and (time.and (hm.and dist'))

theorem center_gap (hx : Ev (x ∈ l.tube r)) :
    depth x - depth (ctr l x) ≲ r ^ (0.36 : ℝ) :=
  (depth_lip ((h.tube_hall hx).mono le_of_lt)
    ((h.center_hall (hx.mono And.left)).mono fun a => le_trans (by norm_num) a)).trans
    (tube_dist hx)

theorem before (hx : Ev (x ∈ l.tube r)) (hr : Ev (depth x < 0.130)) :
    Ev (x 0 < l.pass) := by
  have hh : Ev (|depth x - depth (ctr l x)| < r ^ (0.1 : ℝ)) := by
    ugrow [pitch, h.center_gap hx]
  filter_upwards [hx, hr, hh, h.progress] with i hx hr hh hp
  by_contra! he
  have hi : _ ≤ depth (ctr l x) := hp.above _ hx.1 he
  linarith only [hr, (abs_lt.mp hh).1, hi]

theorem just_after (hx : Ev (x ∈ l.tube r)) (ht : Ev (x 0 < l.pass + r)) :
    Ev (depth x < 0.130 + 2 * r ^ (0.1 : ℝ)) := by
  let s : Hy ℝ := min (x 0) l.pass
  have hs : Ev (s ∈ l.interval ∧ s ≤ l.pass ∧ |x 0 - s| ≤ r) := by
    filter_upwards [hx, h.base.order, r_pos, ht] with i hx ho hr ht
    exact ⟨⟨lt_min hx.1.1 (ho.1.trans (ho.2.1.trans ho.2.2.1)),
      (min_le_left ..).trans_lt hx.1.2⟩, min_le_right .., by
        dsimp only [s]; rw [abs_le]; grind⟩
  have close : dist (ctr l x) (l.z s) ≲[subp] r :=
    (z_lip h.base (hx.mono And.left) (hs.mono And.left)).trans
      (by ugrow [show Ev (|x 0 - s| ≤ r) from hs.mono fun e => e.2.2])
  have gap : Ev (depth x - depth (l.z s) < r ^ (0.1 : ℝ)) := by
    have dl := depth_lip ((h.tube_hall hx).mono le_of_lt)
      ((h.center_hall (hs.mono And.left)).mono fun e => le_trans (by norm_num) e)
    ugrow [pitch, dl, triangle x (ctr l x) (l.z s), tube_dist hx, close]
  filter_upwards [gap, hs, h.progress] with i gap hs hp
  have lo : depth (l.z s) ≤ _ := hp.below _ hs.1 hs.2.1
  linarith only [lo, gap]

/-- A point just past the entrance threshold is near the open approximate
past. This allows arbitrarily flat estimates even though radial progress
only localizes the crossing up to an error. -/
theorem near_past (hx : Ev (x ∈ l.tube r)) (ht : Ev (x 0 < l.pass + r)) :
    ∃ y : Hy P4, Ev (depth y < 0.130) ∧ (‖x - y‖ ≲[subp] r ^ (0.1 : ℝ)) ∧
      Ev (segment ℝ y x ⊆ hall) := by
  let δ : Hy ℝ := 20 * r ^ (0.1 : ℝ)
  let y : Hy P4 := (1 + δ) • x
  have small : Ev (0 < r ^ (0.1 : ℝ) ∧ r ^ (0.1 : ℝ) < 0.01) := by ugrow [pitch]
  have close : ‖x - y‖ ≲[subp] r ^ (0.1 : ℝ) := by
    have eq : Ev (‖x - y‖ = |20 * r ^ (0.1 : ℝ)| * ‖x‖) :=
      .of_forall (by intro; dsimp only [y, δ]; simp [add_smul, norm_smul])
    ugrow [eq, h.base.tube_bound hx]
  refine ⟨y, ?_, close, ?_⟩
  · filter_upwards [small, h.just_after hx ht] with i small dep
    have pos : 0 < 1 + δ := by unfold δ; linarith only [small]
    rw [depth, radF_lt_iff (by norm_num) (by norm_num)]
    dsimp only [y]
    rw [sp_smul, rad_smul, abs_of_pos pos]
    have p : 0 < 0.130 + 2 * r ^ (0.1 : ℝ) := by linarith only [small]
    rw [depth, radF_lt_iff p (by linarith only [small])] at dep
    apply lt_trans _ (mul_lt_mul_of_pos_left dep pos)
    rw [rflip, rflip, ← mul_div_assoc, div_lt_div_iff₀ (by norm_num) p]
    unfold δ
    linarith only [small]
  · refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    apply depth_near (by norm_num) (by norm_num) (by norm_num)
      (h.center_hall (hx.mono And.left))
    change dist z (ctr l x) ≺ 1
    have le := seg_dist (hz.mono fun h => segment_symm ℝ y x ▸ h)
    simp only [← dist_eq_norm] at close
    ugrow [le, triangle z x (ctr l x), triangle y x z, close, tube_dist hx, pitch]

theorem shift {P : Hy ℝ} {L : Hy Op} {Δ : Hy (P4 → Mat 4 4)}
    (dft : Drift B P L Δ) : Shift B l L.uncurry Δ where
  close _ hx := dft.close (h.tube_hall hx)
  principal _ hx := dft.principal (h.tube_hall hx)
  leading _ hx := dft.leading (h.tube_hall hx)
  early {x} hx := by
    obtain ⟨y, dy, close, seg⟩ := h.near_past (hx.mono And.left) (hx.mono And.right)
    intro n k
    refine (jetAt_flat_segment (x := y) (k := k + 10 * n) ?_ (fun _ hz =>
      dft.close ((seg.and hz).mono fun e => e.1 e.2) (k + 10 * n))
      (by ugrow [pitch, close]) (.of_forall (Nat.le_add_right ..))).mono ?_
    · filter_upwards [dft.early, dy, seg] with i early dy seg a _
      have m : depth y ∈ Ioo 0.126 0.130 := ⟨seg (left_mem_segment ..), dy⟩
      have zero : L.uncurry - B.L =ᶠ[𝓝 y] 0 := by
        filter_upwards [continuous_depth.continuousAt (isOpen_Ioo.mem_nhds m)]
          with z mz using sub_eq_zero.mpr (early z mz.1 mz.2)
      rw [(zero.iteratedFDeriv ℝ a).eq_of_nhds]
      simp
    · simp only [Nat.add_sub_cancel_left, pow_mul]
      have b : ‖x - y‖ ^ 10 ≲[subp] r := by ugrow [close, pitch]
      ugrow [pitch, b.pow n]

end Track

end

section
/-!
## Cross-clearance in periodized tubes

Conversion from physical collision estimates on ray centers into
the clash and localization properties of the periodic guards.
The estimates need only consider collisions of *different legs*.
-/

open Stabilization.McRepair (outside)
open SmoothBranching.Micro

variable [Zoom] [Zoom.Early]
variable {p : Hy ℕ} {g : Hy Fabric} {B : Hy BackgroundE} {avoid : Hy (Set P4)}
  {l : Hy Lane} {d : Hy BeamPath} {x y : Hy P4} {t : Hy ℝ}

variable {δ : Hy ℝ}

omit [Zoom.Early] in
private theorem log_close {u v : Hy ℝ} (hu : Ev (0 < u)) (hv : Ev (0 < v))
    (bu : 1 ≲[subp] u) (bv : 1 ≲[subp] v) : Real.log u - Real.log v ≲[subp] u - v := by
  have le : Ev (|Real.log u - Real.log v| ≤ |u - v| / v + |u - v| / u) := by
    filter_upwards [hu, hv] with i hu hv
    rw [abs_le']
    constructor
    · rw [← Real.log_div hu.ne' hv.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans
        (le_add_of_le_of_nonneg ?_ (by positivity))
      rw [div_sub_one hv.ne']
      gcongr
      exact le_abs_self _
    · rw [neg_sub, ← Real.log_div hv.ne' hu.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans
        (le_add_of_nonneg_of_le (by positivity) ?_)
      rw [div_sub_one hu.ne', abs_sub_comm]
      gcongr
      exact le_abs_self _
  ugrow [le, bu, bv]

namespace Track

variable (h : Track p g B avoid l d)
include h

theorem time_limit (hy : Ev (y ∈ d.tube (width r))) :
    Ev (|y 0| ≤ Real.exp (10 * T)) := by
  filter_upwards [hy, h.extent, T_tick.1] with i hy he hp
  have hy' : _ ∧ _ := hy.1
  rw [he.1, he.2] at hy'
  exact (abs_lt.mpr hy').le.trans (Real.exp_le_exp.mpr (by linarith only [hp]))

/-- Given a physical collision that localizes time, localize the event
in the chamber. -/
theorem near_hit (hy : Ev (y ∈ d.tube (width r))) (small : δ ≺[subp] 1)
    (hit : y 0 - Real.exp l.event ≲[subp] δ * rad y) :
    Ev (Inside 0.138 y) ∧ Real.log (y 0) - l.event ≲[subp] δ := by
  have pos : Ev (0 < Real.exp l.event) := .of_forall (Real.exp_pos _)
  have bound : Real.exp l.event ≐[subp] 1 := by ugrow [exp_mac h.base.event, mac_subp]
  have info : Ev (0 < y 0) ∧ (1 ≲[subp] y 0) ∧
      (y 0 - Real.exp l.event ≲[subp] δ) := by ugrow [hit, small, h.radius hy, pos, bound]
  have close : Real.log (y 0) - l.event ≲[subp] δ := by
    simpa using (log_close info.1 pos info.2.1 bound.2).trans info.2.2
  refine ⟨?_, close⟩
  have ht := (h.near_time (t := Real.log (y 0)) (by ugrow [close, small])).mono And.left
  let z : Hy P4 := l.z (Real.log (y 0))
  have deep : Ev (0.139 < depth z) :=
    depth_near (by norm_num) (by norm_num) (by norm_num) h.event_deep
      (by unfold z; ugrow [z_lip h.base ht h.base.event_mem, close, small])
  apply inside_near (by norm_num) (by norm_num) (by norm_num) (deep.mono le_of_lt)
  have hc : Ev (ofF z = ctrP d y) :=
    ((h.center ht).and info.1).mono fun e => e.1.trans (congrArg _ (Real.exp_log e.2))
  have e : Ev (dist y (ofF z) = dist y (ctrP d y) ∧ rad (ofF z) = rad (ctrP d y)) :=
    hc.mono fun e => by simp [e]
  ugrow [e, road_close hy]

end Track

omit [Zoom.Early] in
private theorem collision_gap {y' : Hy P4} {n : Hy ℤ} {z z' : Hy P4}
    (he : Ev (y = dy n y'))
    (h : dist y z ≲[subp] δ * rad y) (h' : dist y' z' ≲[subp] δ * rad y') :
    dist z (dy n z') ≲[subp] δ * rad y := by
  have e : Ev (dist y (dy n z') = 2 ^ n * dist y' z' ∧ rad y = 2 ^ n * rad y') :=
    he.mono fun he => ⟨by
      rw [he, dy, dy, dist_smul₀, Real.norm_of_nonneg (by positivity)], by rw [he, rad_dy]⟩
  ugrow [e, h, h', triangle z y (dy n z')]

variable {m : ℕ} {a : Hy (Plan m)} {i i' : Fin 4} {j j' : Fin m}

namespace Layout

variable (h : Layout a)
include h

omit [Zoom.Early] in
theorem event_eq (i : Fin 4) (j : Fin m) :
    Ev ((a.lane i j).z (a.lane i j).event = a.event j) :=
  h.center.mono fun e => e _ _

theorem collision (ne : i ≠ i') {n : Hy ℤ} {y' : Hy P4}
    (hy : Ev (y ∈ (a.path i j).tube (width r)))
    (hy' : Ev (y' ∈ (a.path i' j').tube (width r)))
    (he : Ev (y = dy (n * a.p) y'))
    (near : dist y (ctrP (a.path i j) y) ≲[subp] δ * rad y)
    (near' : dist y' (ctrP (a.path i' j') y') ≲[subp] δ * rad y')
    (small : δ ≲[subp] r ^ (0.2 : ℝ)) :
    j = j' ∧ Ev (n = 0) ∧ Ev (Inside 0.138 y) ∧
      Real.log (y 0) - (a.lane i j).event ≲[subp] δ := by
  have t := h.track i j
  have gap := collision_gap he near near'
  obtain ⟨rfl, zero, time, -⟩ := h.clear i i' ne j j' n (y 0) (y' 0)
    ((t.time_limit hy).and ((h.track i' j').time_limit hy'))
    (gap.trans (show _ ≲[subp] _ * rad (ctrP (a.path i j) y) by ugrow [small, road_rad hy]))
  have e : Ev (y 0 - ofF (a.event j) 0 = y 0 - Real.exp (a.lane i j).event) := by
    filter_upwards [h.event_eq i j, t.event_zero, t.ofF_zero (t.base.mem t.base.event_mem)]
      with k e e0 e1
    rw [← e, e1, e0]
  refine ⟨rfl, zero, t.near_hit hy (by ugrow [pitch, small]) ?_⟩
  ugrow [time.trans gap, e]

theorem clear_outside (ne : i ≠ i') (j j' : Fin m) :
    Ev (∀ x ∈ outside 0.128, ∀ (k k' : ℤ),
      dy (k * a.p) x ∈ (a.path i j).tube (width r) →
      dy (k' * a.p) x ∉ (a.path i' j').tube (width r)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ev_forall.mpr fun k => ev_forall.mpr fun k' =>
    ev_imp.mpr fun hy => ev_not.mpr fun hy' => ?_
  obtain ⟨_, _, hit, _⟩ := h.collision (n := k - k') (δ := width r) ne hy hy'
    (.of_forall (by intro; rw [← dy_add, sub_mul, sub_add_cancel]))
    (by ugrow [road_dist hy, road_rad hy])
    (by ugrow [road_dist hy', road_rad hy'])
    (by unfold width; ugrow [pitch])
  obtain ⟨_, h1, h2⟩ := (hx.and hit).exists
  have hi := inside_scale h2 (shift (-(k * a.p)))
  rw [exp_shift, ← dy, dy_neg_dy] at hi
  exact (hi.2.trans (h1.2 hi.1)).not_ge (by norm_num)

end Layout

omit [Zoom] [Zoom.Early] in
theorem tor_add (P : ℝ) (k : WrapIndex) (x : P4) :
    torRadF (sp (vec P k + x)) = torRadF (sp x) := by
  rw [add_comm, sp_add, vec, sp_tx, torRadF_per]

omit [Zoom] [Zoom.Early] in
theorem slot_space {x : P4} {P : ℝ} {k : WrapIndex}
    (hx : 0.126 ≤ depth x) (hx' : 0.126 ≤ depth (vec P k + x)) : k.2 = 0 :=
  guard_slot (y := 0) (by simpa using depth_norm hx')
    (by simpa [grid_zero] using (depth_norm hx).trans_lt (by norm_num : (1 / 4 : ℝ) < 3 / 4))

omit [Zoom] [Zoom.Early] in
theorem slot_dy (x : P4) (p : ℕ) {k : WrapIndex} (hk : k.2 = 0) :
    ofF (vec (shift p) k + x) = dy (k.1 * p) (ofF x) := by
  rw [add_comm, vec, hk, grid_zero, ofF_shift, ← shift_mul, exp_shift, dy]

theorem Track.near (h : Track p g B avoid l d) (hx : Ev (x ∈ l.tube r))
    (near : dist x (ctr l x) ≲[subp] δ) :
    dist (ofF x) (ctrP d (ofF x)) ≲[subp] δ * rad (ofF x) := by
  ugrow [h.compare_tube hx, road_rad (h.to_physical hx), near]

namespace Layout

variable (h : Layout a)
include h

theorem clash (ne : i ≠ i') {k : Hy WrapIndex} {x' : Hy P4}
    (hx : Ev (x ∈ (a.lane i j).tube r)) (hx' : Ev (x' ∈ (a.lane i' j').tube r))
    (he : Ev (x = vec a.P k + x'))
    (near : dist x (ctr (a.lane i j) x) ≲[subp] δ)
    (near' : dist x' (ctr (a.lane i' j') x') ≲[subp] δ)
    (small : δ ≲[subp] r ^ (0.2 : ℝ)) :
    Ev (j = j' ∧ k = 0 ∧ 0.138 < torRadF (sp x)) ∧ dist x (a.event j) ≲[subp] δ := by
  have t := h.track i j
  have t' := h.track i' j'
  have hk : Ev (k.2 = 0) := by
    filter_upwards [he, t.tube_hall hx, t'.tube_hall hx'] with o e d d'
    exact slot_space d'.le (e ▸ d.le)
  have dy' : Ev (ofF x = dy (k.1 * a.p) (ofF x')) :=
    (he.and hk).mono fun e => (congrArg _ e.1).trans (slot_dy _ _ e.2)
  obtain ⟨eq, zero, deep, time⟩ := h.collision ne (t.to_physical hx) (t'.to_physical hx')
    dy' (t.near hx near) (t'.near hx' near') small
  constructor
  · filter_upwards [zero, hk, deep, t.tor hx] with o h₁ h₂ dep tor
    rw [tor]
    exact ⟨eq, Prod.ext h₁ h₂, inside_iff.mp dep⟩
  · have e : Ev (x 0 - (a.lane i j).event = Real.log (ofF x 0) - (a.lane i j).event
        ∧ dist x (a.event j) = dist x ((a.lane i j).z (a.lane i j).event)) :=
      ((t.ofF_zero hx).and (h.event_eq i j)).mono fun e => by simp [e.1, e.2]
    unfold ctr at near
    ugrow [e, time, z_lip t.base (hx.mono And.left) t.base.event_mem, near,
      triangle x ((a.lane i j).z (x 0)) ((a.lane i j).z (a.lane i j).event)]

end Layout

def centerCore (l : Lane) (r : ℝ) : Set P4 :=
  {x ∈ l.tube r | dist x (ctr l x) < r ^ (0.498 : ℝ)}

def copiesOf (P : ℝ) (s : Set P4) : Set P4 := {x | ∃ k, vec P k + x ∈ s}

def build (a : Plan m) (r : ℝ) : Stage m where
  event := a.event
  lane := a.lane
  hard i j := copiesOf a.P ((a.lane i j).tube r)
  core i j := copiesOf a.P (centerCore (a.lane i j) r)

def crossing (a : Plan m) (j : Fin m) (r : ℝ) := Metric.ball (a.event j) (r ^ (0.45 : ℝ))

omit [Zoom] [Zoom.Early] in
theorem near_iff (P : ℝ) (y : P4) (R : ℝ) (x : P4) :
    Near P y R x ↔ x ∈ copiesOf P (Metric.ball y R) := by
  constructor
  · rintro ⟨n, k, h⟩
    exact ⟨(n, k), by rw [add_comm]; exact h⟩
  · rintro ⟨⟨n, k⟩, h⟩
    exact ⟨n, k, by rwa [add_comm]⟩

namespace Layout

variable (h : Layout a)
include h

theorem clash_guard : Ev (∀ i i' j j', i ≠ i' →
    ∀ x ∈ (a.lane i j).tube r, ∀ x' ∈ (a.lane i' j').tube r, ∀ k, x = vec a.P k + x' →
      j = j' ∧ k = 0 ∧ 0.138 < torRadF (sp x)) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun i' =>
    eventually_all.mpr fun j => eventually_all.mpr fun j' =>
      eventually_all.mpr fun ne => ?_
  exact ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    ev_forall.mpr fun _ => ev_imp.mpr fun hx' =>
      ev_forall.mpr fun _ => ev_imp.mpr fun he =>
        (h.clash (δ := r ^ (0.36 : ℝ)) ne hx hx' he
          (by ugrow [tube_dist hx]) (by ugrow [tube_dist hx']) (by ugrow [pitch])).1

theorem clash_core : Ev (∀ i i' j, i ≠ i' →
    ∀ x ∈ centerCore (a.lane i j) r, ∀ x' ∈ centerCore (a.lane i' j) r, ∀ k,
      x = vec a.P k + x' → dist x (a.event j) < r ^ (0.495 : ℝ)) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun i' => eventually_all.mpr fun j =>
    eventually_all.mpr fun ne => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun x' => ev_imp.mpr fun hx' =>
        ev_forall.mpr fun k => ev_imp.mpr fun he => ?_
  have hd := (h.clash (δ := r ^ (0.498 : ℝ)) ne (hx.mono And.left) (hx'.mono And.left) he
    (.of_le (dpos ..) (hx.mono fun e => e.2.le))
    (.of_le (dpos ..) (hx'.mono fun e => e.2.le))
    (by ugrow [pitch])).2
  ugrow [hd, pitch]

theorem inside_cross : Ev (∀ i j, ∀ x ∈ crossing a j r, let l := a.lane i j
    x ∈ l.tube r ∧ l.gate₂ < x 0 ∧ x 0 < T ∧ 0.138 < depth x ∧
      dist x (ctr l x) < r ^ (0.44 : ℝ)) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (h.track i j).event_ball ((hx.and (h.event_eq i j)).mono fun e => by rw [e.2]; exact e.1)

/-- The unshifted slot is alone near the event. This follows from
clash clearance of *distinct* legs by testing against a second leg. -/
theorem alone (i : Fin 4) (j : Fin m) : Ev (∀ x ∈ crossing a j r, ∀ k,
    vec a.P k + x ∈ (a.lane i j).tube r → k = 0) := by
  obtain ⟨i', ne⟩ := exists_ne i
  filter_upwards [h.inside_cross, h.clash_guard] with o hi hc x hx k hk using
    (hc _ _ _ _ ne.symm _ hk x (hi i' j _ hx).1 k rfl).2.1

omit [Zoom] [Zoom.Early] h in
private theorem join (P : ℝ) (x : P4) (k m : WrapIndex) :
    vec P k + x = vec P (k - m) + (vec P m + x) := by
  rw [vec_sub, ← add_assoc, sub_add_cancel]

theorem arranged : Ev (Arranged a.P r (build a r)) := by
  have halls : Ev (∀ i j, (a.lane i j).tube r ⊆ hall) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (h.track i j).hall_sub
  filter_upwards [h.center, halls, h.clash_guard, h.clash_core, h.inside_cross] with
    o cen halls cg cc hi
  exact {
    core := fun _ _ _ ⟨k, hk⟩ => ⟨k, hk.1⟩
    hard := by
      rintro i j x ⟨k, hk⟩
      rw [← tor_add a.P k]
      exact lt_of_lt_of_le (halls i j hk) (le_torRadF _)
    at_event := cen
    hall := halls
    crossing := fun i j _ hx =>
      let ⟨t, g, _, d, _⟩ := hi i j _ hx
      ⟨t, g, d⟩
    near := fun i j _ hx =>
      let ⟨k, hk⟩ := (near_iff ..).mp hx
      ⟨k, (hi i j _ hk).1⟩
    clash := by
      rintro i i' j j' x ne ⟨k, hk⟩ ⟨k', hk'⟩
      obtain ⟨eq, _, deep⟩ := cg _ _ _ _ ne _ hk _ hk' _ (join ..)
      rw [tor_add] at deep
      exact ⟨eq, deep⟩
    focus := fun ne ⟨k, hk⟩ ⟨_, hk'⟩ =>
      (near_iff ..).mpr ⟨k, cc _ _ _ ne _ hk _ hk' _ (join ..)⟩
  }

theorem active : Active a.B a.P (build a r) :=
  ⟨h.time, h.clock.mono (fun hp => shift_pos (by exact_mod_cast hp)), h.arranged,
    fun i j => (h.track i j).base⟩

end Layout

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep
