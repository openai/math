module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Radii

/-!
# Localization at an axis

Proofs for `Radii`. If the regularized distance to the axes is tiny
(beyond level-1 prices), so is the spatial distance to one of them
measured in its local frame, even inside an entire tiny neighborhood.
This uses tile clearance and derivative bounds for the charts.
The axis follows the slices' normal exactly, giving the required
timelike control for local energy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false

noncomputable section

section
open scoped Ultra.Grow
namespace Rail
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stab.Laser.Ray
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Periodicity -/

section Period

open PDE

variable {s : Site} {b : Bool}

theorem pos (hk : 0 < s.K) (x : V 4) : 0 < s.radius b x :=
  (inv_pos.mpr hk).trans_le (s.inv_le_radius b x)

theorem radius_shift (a : V 4)
    (h : MapsTo (· + a) (s.axis b) (s.axis b))
    (h' : MapsTo (· + -a) (s.axis b) (s.axis b)) (x : V 4) :
    s.radius b (x + a) = s.radius b x := by
  have e : (· + a) '' s.axis b = s.axis b :=
    h.image_subset.antisymm fun y hy => ⟨_, h' hy, neg_add_cancel_right y a⟩
  have t := Metric.infEDist_image (t := s.axis b) (x := x) (isometry_add_right a)
  rw [e] at t
  rw [Site.radius, Site.radius, t]

theorem axis_space (n : Freq) : MapsTo (· + latt4 n) (s.axis b) (s.axis b) := by
  rintro _ ⟨i, t, m, hi, hb, ht, rfl⟩
  refine ⟨i, t, m + n, hi, hb, ht, ?_⟩
  change (_ + latt4 m) + _ = _ + latt4 (m + n)
  rw [latt4_add, add_assoc]

theorem axis_time {d : ℤ} (h : s.way.Repeat d) :
    MapsTo (· + tx (Cyl.shift d) 0) (s.axis b) (s.axis b) := by
  rintro _ ⟨i, t, m, hi, hb, ht, rfl⟩
  refine ⟨i.shift d, t, m, (h.has i).mpr hi, hb, ht, ?_⟩
  rw [h.chart hi, add_right_comm]

theorem per : PerOn univ (s.radius b) :=
  PerOn.mk fun x _ n => radius_shift _ (axis_space n) (by rw [← latt4_neg]; exact axis_space _) x

theorem weight (h : s.way.Good) (hk : 0 < s.K) : Storm.Weight s.period (s.radius b) where
  cont := (s.lipschitz_radius b).continuous
  pos := pos hk
  per := per
  time := by
    intro t
    funext y
    change s.radius b (tx (t + s.period) y) = s.radius b (tx t y)
    rw [show tx (t + s.period) y = tx t y + tx s.period 0 by simpa using tx_add t s.period y 0]
    apply radius_shift
    · exact axis_time (by simpa only [one_mul] using! h.repeat_echo 1)
    · rw [Site.period, ← tx_neg, ← Cyl.shift_neg, neg_zero]
      exact axis_time (by simpa only [neg_one_mul] using! h.repeat_echo (-1))

open Storm

theorem of_reduce {K B δ : ℝ} {R : V 4 → ℝ} {A : V 4 → Mat 4 4}
    (hr : PerOn univ R) (ha : PerOn univ A)
    (h : ∀ x, ‖sp x‖ ≤ 1 / 2 → ReachAt K R A B δ x)
    (x : V 4) : ReachAt K R A B δ x := by
  have k := h (reduce4 x) (by rw [sp_reduce4]; exact norm_reduce_le _)
  obtain ⟨n, e⟩ := exists_reduce4 x
  rw [e] at k
  have near {y} (hy : ‖y - x‖ < B⁻¹) :
      ‖y + latt4 n - (x + latt4 n)‖ < B⁻¹ := by rwa [add_sub_add_right_eq_sub]
  rcases k with k | ⟨z, hz, h⟩
  · left
    intro y hy
    rw [← hr.add_latt4 (mem_univ _) n]
    exact k _ (near hy)
  right
  refine ⟨fun t => z t - latt n, ?_, ?_⟩
  · rw [time_add_latt4] at hz
    intro t ht
    refine ⟨(hz t ht).1.sub contDiffAt_const, ?_⟩
    rw [deriv_sub_const, ← ha.add_latt4 (mem_univ _) n, ← tx_add_latt, sub_add_cancel]
    exact (hz t ht).2
  · intro y hy
    have k := h _ (near hy)
    rw [hr.add_latt4 (mem_univ _), sp_add_latt4, time_add_latt4] at k
    rwa [sub_sub_eq_add_sub]

end Period

/-! ## The axis as a timelike curve -/

local notation "L" => Way.L

theorem norm_tx₀ (t : ℝ) : ‖(tx t 0 : V 4)‖ = |t| := by
  rw [norm_tx, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _)]

theorem time_le (z : V 4) : |z 0| ≤ ‖z‖ := norm_le_pi_norm z 0

def foot (z : V 4) : V 4 := tx (z 0) 0

theorem foot_le (z : V 4) : ‖foot z‖ ≤ ‖z‖ :=
  (norm_tx₀ _).trans_le (time_le z)

section Frame

variable (W : Way) (b : Bool) (i : UnitID)

/-- Seen in a chart near the vertex. -/
structure View (x z : V 4) : Prop where
  has : W.has i
  origin : b = i.origin
  eq : W.chart i z = x
  small : ‖z‖ ≤ L

/-- Vertex-chart time seen at chamber time `t`. -/
def tick (t : ℝ) : ℝ := W.loc i (tx t 0) 0

/-- Continuation of the axis beyond the short segment used for the radius. -/
def car (t : ℝ) : V 4 := W.chart i (tx (tick W i t) 0)

def line (t : ℝ) : V 3 := sp (car W i t)

namespace View

variable {W b i}
variable {x z : V 4} (h : View W b i x z) (g : W.Good)

include h in
theorem foot_view : View W b i (W.chart i (foot z)) (foot z) :=
  ⟨h.has, h.origin, rfl, (foot_le z).trans h.small⟩

include h g

theorem loc : W.loc i x = z := by
  rw [← h.eq, g.loc_chart h.has ((time_le z).trans (h.small.trans (by norm_num [Way.L])))]

theorem zoom : ‖W.zoom i x‖ ≤ 0.01 := by
  rw [← h.eq]
  refine (g.chart_bound h.has (h.small.trans (by norm_num [Way.L]))).trans ?_
  exact (mul_le_mul_of_nonneg_left h.small (by norm_num)).trans (by norm_num [Way.L])

theorem tile : x ∈ W.tile i :=
  (h.zoom g).trans (by norm_num)

theorem central : rad (sp x) < 0.10 :=
  g.near h.has _ ((h.zoom g).trans (by norm_num))

theorem id_eq {j z'} (h' : View W b j x z') : i = j :=
  g.tile_unique h.has h'.has (h.origin.symm.trans h'.origin) (h.tile g) (h'.tile g)

theorem tick_eq : tick W i (x 0) = z 0 := by
  change W.loc i x 0 = _
  rw [h.loc g]

theorem car_eq : car W i (x 0) = W.chart i (foot z) := by rw [car, h.tick_eq g]; rfl

end View

variable {W b i} {t : ℝ}

theorem car_time (g : W.Good) (hi : W.has i) (ht : |W.zoomTime i t| ≤ 1.2) :
    car W i t 0 = t := by
  rw [car, W.chart_time, tx_zero, tick, ← W.chart_time, g.chart_loc hi ht, tx_zero]

theorem tick_cd (g : W.Good) (hi : W.has i) (ht : |W.zoomTime i t| ≤ 1.2) :
    ContDiffAt ℝ 1 (tick W i) t :=
  (contDiffAt_pi.mp ((g.loc_cd hi ht).comp t ((txCLE 3).contDiff.contDiffAt.comp _
    (contDiffAt_id.prodMk contDiffAt_const))) 0).of_le (by simp)

/-- The principal matrix normalizes one copy of the time index. -/
theorem normal_speed {M : Mat 4 4} (h : Sliced M) (c : ℝ)
    (hc : (c • sliceNormal M) 0 = 1) (j : Fin 4) :
    (c • sliceNormal M) j + EAlg.Reduced.psym (EAlg.Reduced.encode M) 0 j = 0 := by
  have hc' : c * -(√(-M⁻¹ 0 0))⁻¹ = (M⁻¹ 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left ((mul_assoc _ _ _).trans hc)
  rw [EAlg.Reduced.psym_decode, EAlg.Reduced.decode_encode_sliced h]
  change c * (-(√(-M⁻¹ 0 0))⁻¹ * M⁻¹ j 0) + (-M⁻¹ 0 0)⁻¹ * M⁻¹ 0 j = _
  rw [← mul_assoc, hc', h.toLorentz.inv.isSymm.apply 0 j, inv_neg, neg_mul, add_neg_cancel]

def Rolling (W : Way) (b : Bool) (i : UnitID) (t : ℝ) : Prop :=
  ContDiffAt ℝ 1 (line W i) t ∧
    ‖deriv (line W i) t +
      (fun j => Boiler.aof b W.g (tx t (line W i t)) 0 j.succ)‖ ≤ 0

theorem car_velocity (g : W.Good) (hi : W.has i)
    (ht : |W.zoomTime i t| < 1.2) (he : |tick W i t| ≤ 2)
    (hm : rad (sp (car W i t)) < 0.10) :
    Rolling W i.origin i t := by
  have hc := tick_cd g hi ht.le
  refine ⟨?_, ?_⟩
  · have d : ContDiffAt ℝ 1 (W.chart i) (tx (tick W i t) 0) :=
      (g.chart_cd hi (z := tx (tick W i t) 0) he).of_le (by simp)
    have e : ContDiffAt ℝ 1 (fun s => (tx (tick W i s) 0 : V 4)) t :=
      (txCLE 3).contDiff.contDiffAt.comp t (hc.prodMk contDiffAt_const)
    have p : ContDiffAt ℝ 1 (car W i) t := d.comp t e
    exact contDiff_sp.contDiffAt.comp t p
  let T s := W.ζ i * tick W i s
  let M := W.met i.origin (car W i t)
  let v := deriv T t • sliceNormal M
  have d : DifferentiableAt ℝ T t := (hc.differentiableAt one_ne_zero).const_mul _
  have hv : HasDerivAt (car W i) v t := by
    have e : car W i = W.center i ∘ T := funext fun _ => W.chart_center ..
    unfold v M
    rw [e]
    exact (g.axis hi he).center_velocity.scomp t d.hasDerivAt
  have ha : v 0 = 1 := by
    refine (hasDerivAt_pi.mp hv 0).unique ((hasDerivAt_id' t).congr_of_eventuallyEq ?_)
    have cont : Continuous (fun s => |W.zoomTime i s|) := by unfold Way.zoomTime; fun_prop
    exact (cont.continuousAt.eventually (gt_mem_nhds ht)).mono fun _ h => car_time g hi h.le
  have dl : HasDerivAt (line W i) (sp v) t :=
    hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mp hv j.succ
  have eq : tx t (line W i t) = car W i t :=
    (congrArg (tx · (line W i t)) (car_time g hi ht.le).symm).trans (tx_sp _)
  rw [dl.deriv, eq, Boiler.aof_apply _ _ (hm.le.trans (by norm_num)), norm_le_zero_iff]
  ext j
  exact normal_speed (g.sliced _ (hm.le.trans (by norm_num))) _ ha j.succ

theorem View.rolling {x z} (h : View W b i x z) (g : W.Good) : Rolling W b i (x 0) := by
  rw [h.origin]
  refine car_velocity g h.has ((g.tile_time h.has (h.tile g)).trans_lt (by norm_num)) ?_ ?_
  · rw [h.tick_eq g]; exact (time_le z).trans (h.small.trans (by norm_num [Way.L]))
  · rw [h.car_eq g]; exact h.foot_view.central g

end Frame

/-! ## Distance and witnesses -/

section Witness

open Metric PDE

variable {s : Site} {b : Bool} {i : UnitID} {x z : V 4}

theorem sp_dist (x y : V 4) : ‖sp x - sp y‖ ≤ ‖x - y‖ := by rw [← sp_sub]; exact norm_sp_le _

theorem norm_sub_foot (z : V 4) : ‖z - foot z‖ = ‖sp z‖ := by
  rw [show z - foot z = tx 0 (sp z) by
    simpa only [tx_sp, sub_self, sub_zero] using! (tx_sub (z 0) (z 0) (sp z) 0).symm]
  rw [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]

theorem foot_radius (h : View s.way b i x z) (hz : ‖z‖ ≤ L / 4) :
    s.radius b x ≤ s.K⁻¹ + ‖x - s.way.chart i (foot z)‖ := by
  have ha : s.way.chart i (foot z) ∈ s.axis b := by
    refine ⟨_, _, 0, h.has, h.origin, (time_le z).trans hz, ?_⟩
    change _ = _ + latt4 0
    rw [latt4_zero, add_zero]
    rfl
  rw [s.radius_eq_infDist b ⟨_, ha⟩, ← dist_eq_norm]
  exact add_le_add le_rfl ((min_le_right ..).trans (infDist_le_dist_of_mem ha))

theorem latt_test {y : V 4} {m : Freq}
    (hx : ‖sp x‖ ≤ 0.6) (hy : ‖sp y‖ ≤ 0.10)
    (h : ‖x - (y + latt4 m)‖ ≤ 0.1) : m = 0 := by
  have a := (sp_dist _ _).trans h
  rw [sp_add_latt4, ← sub_sub] at a
  have b := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hx hy)) a)
  rw [sub_sub_cancel] at b
  ext j
  have d : |(m j : ℝ)| < 1 := ((norm_le_pi_norm (latt m) j).trans b).trans_lt (by norm_num)
  rw [abs_lt] at d
  norm_cast at d
  change m j = 0
  omega

theorem witness (g : s.way.Good) (hk : 0 < s.K)
    (hx : ‖sp x‖ ≤ 0.6) (hr : s.radius b x < 0.1) :
    ∃ i y z, View s.way b i y z ∧ ‖z‖ ≤ L / 4 ∧ sp z = 0 ∧ ‖x - y‖ ≤ s.radius b x := by
  have e : (s.axis b).Nonempty := by
    by_contra! he
    rw [Site.radius, he, infEDist_empty, min_eq_left le_top, ENNReal.toReal_one] at hr
    linarith only [hr, inv_pos.mpr hk]
  have lt : infDist x (s.axis b) < s.radius b x := by
    have a := s.radius_eq_infDist b e x
    rcases min_choice 1 (infDist x (s.axis b)) with h | h <;>
      rw [h] at a <;> linarith only [hr, a, inv_pos.mpr hk]
  obtain ⟨_, ⟨i, t, m, hi, hb, ht, rfl⟩, hd⟩ := (infDist_lt_iff e).mp lt
  have htz := (norm_tx₀ t).trans_le ht
  have v : View s.way b i _ (tx t 0) := ⟨hi, hb, rfl, htz.trans (by norm_num [Way.L])⟩
  refine ⟨_, _, _, v, htz, sp_tx .., ?_⟩
  rw [dist_eq_norm] at hd
  change ‖x - (_ + latt4 m)‖ < _ at hd
  have zero := latt_test hx ((norm_le_rad _).trans (v.central g).le) (hd.trans hr).le
  rw [zero, latt4_zero, add_zero] at hd
  exact hd.le

end Witness

/-! ## Stability under infinitesimal perturbations

"Tiny" refers to level 1 below. -/

local notation "β" => Budget.level 1

section Tiny

variable {x y z : Hy (V 4)}

theorem tiny_lt {a : Hy ℝ} (h : a ≺[β] 1) {c : ℝ} (hc : 0 < c) : Ev (a < c) :=
  (h.strict.lt_mul hc).mono fun hi =>
    (le_abs_self _).trans_lt (by simpa only [abs_one, mul_one] using hi)

theorem bump {n : ℕ} {x y : Hy (V n)} (h : ‖x - y‖ ≺[β] 1)
    {c d : ℝ} (hy : Ev (‖y‖ ≤ c)) (hc : c < d) : Ev (‖x‖ ≤ d) := by
  filter_upwards [tiny_lt h (sub_pos.mpr hc), hy] with j ht hy
  exact (sub_le_sub_iff_right ‖y‖).mp
    ((norm_sub_norm_le x y).trans (ht.le.trans (sub_le_sub_left hy d)))

theorem tiny_segment (h : ‖x - y‖ ≺[β] 1) (hz : Ev (z ∈ segment ℝ x y)) :
    ‖z - y‖ ≺[β] 1 := by
  refine Budget.Bound.trans_strict (.of_le (.of_forall (norm_nonneg _)) ?_) h
  filter_upwards [hz] with j hz
  rw [← dist_eq_norm, ← dist_eq_norm, ← Metric.mem_closedBall]
  exact (convex_closedBall y _).segment_subset (Metric.mem_closedBall.mpr le_rfl)
    (Metric.mem_closedBall_self dist_nonneg) hz

theorem chord_lip {f : Hy (V 4 → V 4)}
    (hf : ∀ p : Hy (V 4), Ev (p ∈ segment ℝ x y) → SmoothJetAt β 1 f p) :
    ‖f x - f y‖ ≲[β] ‖x - y‖ :=
  (PairAt.of_segment (k := 0) (fun p hp => (hf p hp).jet 1) .rfl).val

end Tiny

variable {l : Loc} {b : Bool} {i : Hy UnitID} {x y z : Hy (V 4)}

abbrev Fit (l : Loc) := Way.Rig l.site.way l.site.K l.site.H

/-- Hypothesis for all the estimates near a chart center. -/
abbrev Sees (l : Loc) (b : Bool) (i : Hy UnitID) (x z : Hy (V 4)) :=
  Ev (View l.site.way b i x z)

namespace Sees

variable (h : Sees l b i y z) (g : Fit l)

include h g

theorem by_event : ‖y - l.site.way.event i‖ ≲[β] 1 :=
  have hloc := (g.fare (h.mono View.has)).chart (h.mono fun v =>
    v.small.trans (by norm_num [Way.L]))
  .trans (.of_ev_eq (h.mono fun v => by rw [v.eq])) hloc.val

variable (ht : ‖x - y‖ ≺[β] 1)
include ht

/-- Perturbing by a tiny amount keeps us in the affine zoom tile,
by mean value for the zoom map. -/
theorem zoom : Ev (‖l.site.way.zoom i x‖ ≤ 0.5) := by
  refine bump ?_ ((h.and g.good).mono fun v => v.1.zoom v.2) (by norm_num)
  exact (chord_lip fun _ hp => (g.fare (h.mono View.has)).zoom
    ((tiny_segment ht hp).bound.norm_gap_trans (h.by_event g))).trans_strict ht

theorem tile : Ev (x ∈ l.site.way.tile i) :=
  (h.zoom g ht).mono fun hg => hg.trans (by norm_num)

/-- Now apply mean value to the actual vertex chart (inverse). -/
theorem loc_lip :
    ‖l.site.way.loc i x - z‖ ≲[β] ‖x - y‖ := by
  have k := chord_lip (x := x) (y := y) fun _ hp =>
    (g.fare (h.mono View.has)).loc (h.zoom g (tiny_segment ht hp))
  exact .trans (.of_ev_eq ((h.and g.good).mono fun v => by rw [v.1.loc v.2])) k

theorem perturb (hz : Ev (‖z‖ ≤ L / 4)) :
    Sees l b i x (l.site.way.loc i x) := by
  have hb := bump ((h.loc_lip g ht).trans_strict ht) hz
    (show L / 4 < L by norm_num [Way.L])
  filter_upwards [h, g.good, hb, h.tile g ht] with j v good hb tile
  exact ⟨v.has, v.origin,
    good.chart_loc v.has ((good.tile_time v.has tile).trans (by norm_num)), hb⟩

omit ht

/-- Move to the axis at the same time. -/
theorem foot_lip :
    ‖y - l.site.way.chart i (foot z)‖ ≲[β] ‖sp z‖ := by
  have k := chord_lip (x := z) (y := foot z) fun _ hp =>
    (g.fare (h.mono View.has)).chart ((h.and hp).mono fun v =>
      (mem_closedBall_zero_iff.mp ((convex_closedBall 0 L).segment_subset
        (mem_closedBall_zero_iff.mpr v.1.small)
        (mem_closedBall_zero_iff.mpr ((foot_le z).trans v.1.small))
        v.2)).trans (by norm_num [Way.L]))
  simp only [sub_sub_sub_cancel_right, norm_sub_foot] at k
  exact .trans (.of_ev_eq (h.mono fun v => by rw [v.eq])) k

theorem line_lip :
    ‖sp y - line l.site.way i (y 0)‖ ≲[β] ‖sp z‖ :=
  .norm_of_le ((h.and g.good).mono fun v => by rw [line, v.1.car_eq v.2]; exact sp_dist ..)
    (h.foot_lip g)

end Sees

/-! ## Tiny radius implies localization -/

/-- If the radius is tiny, we are in a chart with sufficiently small
spatial displacement; the chart covers our whole halo. -/
theorem locate (g : Fit l) (hx : Ev (‖sp x‖ ≤ 0.6))
    (hr : l.radius b x ≺[β] 1) :
    ∃ (i : Hy UnitID) (z : Hy (V 4)), Sees l b i x z ∧ ‖sp z‖ ≲[β] l.radius b x ∧
      ∀ y : Hy (V 4), ‖y - x‖ ≺[β] 1 → Sees l b i y (l.site.way.loc i y) := by
  obtain ⟨i, h⟩ := ev_exists.mp <| (((g.good.and l.huge.pos).and hx).and
    (tiny_lt hr (by norm_num : (0 : ℝ) < 0.1))).mono fun h =>
      witness h.1.1.1 h.1.1.2 h.1.2 h.2
  obtain ⟨y, h⟩ := ev_exists.mp h
  obtain ⟨z, h⟩ := ev_exists.mp h
  have v : Sees l b i y z := h.left
  have k : ‖x - y‖ ≲[β] l.radius b x := .norm_of_le h.right.right.right .rfl
  have t := k.trans_strict hr
  refine ⟨_, _, v.perturb g t h.right.left, .norm_of_le ?_ ((v.loc_lip g t).trans k),
    fun _ he => v.perturb g (he.norm_gap_trans t) h.right.left⟩
  filter_upwards [h.right.right.left] with j e
  simpa only [e, sub_zero] using sp_dist (l.site.way.loc i x) z

/-- By chart uniqueness this controls spatial coordinates in *any*
chart near the vertex. -/
theorem Sees.rate (h : Sees l b i x z) (g : Fit l) :
    ‖sp z‖ ≲[β] l.radius b x := by
  by_cases hr : 1 ≲[β] l.radius b x
  · exact .norm_of_le (h.mono fun v =>
      (norm_sp_le _).trans (v.small.trans (by norm_num [Way.L]))) hr
  have hx := (h.and g.good).mono fun v => (norm_le_rad _).trans
    ((v.1.central v.2).le.trans (show (0.10 : ℝ) ≤ 0.6 from by norm_num))
  obtain ⟨j, z', h', k, -⟩ := locate g hx hr
  refine .trans (.of_ev_eq ?_) k
  filter_upwards [h, g.good, h'] with _ v good v'
  rw [← v.loc good, ← v'.loc good, v.id_eq good v']

theorem positive : Ev (0 < l.radius b x) :=
  l.huge.pos.mono fun hk => pos hk _

theorem inv_bound : l.site.K⁻¹ ≲[β] l.radius b x :=
  .of_le (l.huge.pos.mono fun hk => (inv_pos.mpr hk).le) (.of_forall (l.site.inv_le_radius ..))

/-! ## Comparison in charts and on lanes -/

section Comparison
open Stab.Laser.Focus

theorem Sees.cost (h : Sees l b i x z) (g : Fit l) (hz : Ev (‖z‖ ≤ L / 4)) :
    l.radius b x ≐[β] rr l.site.K z := by
  obtain ⟨hr, hp⟩ := rr_size l.scale z
  constructor
  · refine .trans (.of_le (positive.mono fun h => h.le)
      ((h.and hz).mono fun v => foot_radius v.1 v.2)) ?_
    refine Budget.Bound.trans (.add ?_ ((h.foot_lip g).trans
      (((β).of_bound (size_radius z).1).trans ?_))) ((β).of_bound hr.2)
    · exact .of_le (l.huge.pos.mono fun h => (inv_pos.mpr h).le)
        (hp.mono fun h => le_add_of_nonneg_left h.2)
    · exact .of_le hp.right (l.huge.pos.mono fun h => le_add_of_nonneg_right (inv_pos.mpr h).le)
  · exact ((β).of_bound hr.1).trans
      ((((β).of_bound (size_radius z).2).trans (h.rate g)).add inv_bound)

theorem box (g : Fit l)
    (h : Ev (l.site.has i ∧ b = i.origin ∧ ‖z‖ ≤ L / 4)) :
    l.radius b (l.site.way.chart i z) ≐[β] rr l.site.K z :=
  Sees.cost (i := i) (h.mono fun v =>
    ⟨v.1, v.2.1, rfl, v.2.2.trans (by norm_num [Way.L])⟩) g h.right.right

theorem cone {W : Way} {b : Bool} {i j : UnitID} {x z : V 4} {p : Label}
    (v : View W b i x z) (g : W.Good) (hon : W.On b j p x) (hs : rad (sp z) < L / 4000) :
    x = W.chart j z ∧ b = j.origin ∧ ‖z‖ < L / 1000 := by
  obtain rfl := g.tile_own v.has v.origin (v.tile g) hon
  obtain rfl := v.origin
  refine ⟨v.eq.symm, rfl, ?_⟩
  have hd : x ∈ W.diamond i Way.maxT :=
    ⟨z, show |z 0| + 2 * rad (sp z) < 16 * L from by
      linarith only [hs, (time_le z).trans v.small, Way.L_pos], v.eq⟩
  have hw := g.cone_width hon hd
  rw [v.loc g] at hw
  have hh := (abs_sub_abs_le_abs_sub ..).trans hw
  rw [abs_mul, Half.abs_sign, one_mul, abs_of_nonneg (rad_nonneg _)] at hh
  rw [← tx_sp z, norm_tx, Real.norm_eq_abs]
  exact max_lt (by linarith only [hh, hs, Way.L_pos])
    ((norm_le_rad _).trans_lt (hs.trans (by norm_num [Way.L])))

theorem lane (g : Fit l) {p : Hy Label} (h : Ev (l.site.way.On b i p x)) :
    1 ≲[β] l.radius b x ∨
      ∃ z : Hy (V 4), Ev (x = l.site.way.chart i z ∧ b = i.origin ∧ ‖z‖ < L / 1000) := by
  refine or_iff_not_imp_left.mpr fun hr => ?_
  have hx : Ev (‖sp x‖ ≤ 0.6) := by
    filter_upwards [h, g.good] with _ h g
    have he : rad (sp x) < 0.138 := g.on_field h
    exact (norm_le_rad _).trans (he.le.trans (by norm_num))
  obtain ⟨j, z, v, k, -⟩ := locate g hx hr
  have hr' := ((β).of_bound (size_radius z).2).trans_strict (k.trans_strict hr)
  refine ⟨z, ?_⟩
  filter_upwards [v, g.good, h, tiny_lt hr' (show 0 < L / 4000 by norm_num [Way.L])]
    with _ v g h hs using cone v g h hs

end Comparison

/-! ## Timelike patches -/

open Storm

theorem of_patch {s : Site} {b : Bool} {B : ℝ} {x : V 4} (i : UnitID)
    (h : ∀ y, ‖y - x‖ < B⁻¹ → Rolling s.way b i (y 0) ∧
      s.K⁻¹ + ‖sp y - line s.way i (y 0)‖ ≤ B * s.radius b y) :
    ReachAt s.K (s.radius b) (Boiler.aof b s.g) B 0 x := by
  refine Or.inr ⟨line s.way i, fun t ht => (h (tx t (sp x)) ?_).1, fun y hy => (h y hy).2⟩
  have e : tx t (sp x) - x = tx (t - x 0) 0 := by
    simpa only [tx_sp, sub_self] using (tx_sub t (x 0) (sp x) (sp x)).symm
  rwa [e, norm_tx₀]

/-- Given a huge price, `locate` covers the patch in one chart; the exact
axis velocity and spatial displacement bound give local control. -/
theorem cube (g : Fit l) {B : Hy ℝ} (hB : Huge 1 B) (hx : Ev (‖sp x‖ ≤ 1 / 2)) :
    Ev (ReachAt l.site.K (l.radius b) (Boiler.aof b l.site.g) B 0 x) := by
  by_cases h : Ev (∀ y, ‖y - x‖ < B⁻¹ → B⁻¹ ≤ l.radius b y)
  · exact h.mono Or.inl
  obtain ⟨q, hq⟩ := ev_exists.mp (show Ev (∃ y, ‖y - x‖ < B⁻¹ ∧ l.radius b y < B⁻¹) from
    by simpa using ev_not.mpr h)
  have hlarge := hB.one_strict.antitone (Budget.level_le_subpow ..)
  have tiny : B⁻¹ ≺[β] 1 := by ugrow [hlarge]
  have close (y : Hy (V 4)) (hy : Ev (‖y - x‖ < B⁻¹)) : ‖y - x‖ ≺[β] 1 :=
    Budget.Bound.trans_strict (.norm_of_le (hy.mono le_of_lt) .rfl) tiny
  have hqx := close q hq.left
  obtain ⟨i, _, -, -, halo⟩ := locate g (b := b) (x := q)
    (bump (Budget.Bound.trans_strict (.norm_of_le (.of_forall (sp_dist ..)) .rfl) hqx) hx
      (by norm_num))
    (Budget.Bound.trans_strict (.of_le (positive.mono fun h => h.le)
      (hq.right.mono fun h => h.le)) tiny)
  refine Ev.mp ?_ (.of_forall (of_patch i))
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have v := halo y ((close y hy).norm_gap_trans hqx.norm_gap_symm)
  refine ((v.and g.good).mono fun k => k.1.rolling k.2).and ?_
  have hr : Ev (0 < l.radius b y) := positive
  have gap := hlarge.mul_bound (inv_bound.add ((v.line_lip g).trans (v.rate g)))
    (hr.mono fun h => h.ne')
  filter_upwards [gap.strict.lt, hB.pos, hr] with j hg hb hr
  rw [one_mul, abs_of_pos (mul_pos hb hr)] at hg
  exact (le_abs_self _).trans hg.le

theorem large (g : Fit l) {B : Hy ℝ} (hB : Huge 1 B) :
    Ev (Reach l.site.K (l.radius b) (Boiler.aof b l.site.g) B 0) := by
  have hall : Ev (∀ x, ‖sp x‖ ≤ 1 / 2 →
      ReachAt l.site.K (l.radius b) (Boiler.aof b l.site.g) B 0 x) :=
    ev_forall.mpr fun _ => ev_imp.mpr (cube g hB)
  filter_upwards [hall, l.huge.pos, l.huge.one_lt, hB.one_lt, hB.const_lt (1 + 1)]
    with _ hall hk hk' hb hb'
  refine ⟨hb.le, pos hk, ?_, of_reduce per (Boiler.aof_per _ _) hall⟩
  intro x
  exact (l.site.radius_le b x).trans
    ((add_le_add (inv_le_one_of_one_le₀ hk'.le) le_rfl).trans hb'.le)

theorem reaches (g : Fit l) :
    ∃ B : Hy ℝ, Std 1 B ∧ Ev (Reach l.site.K (l.radius b) (Boiler.aof b l.site.g) B 0) := by
  by_contra h
  obtain ⟨n, -, hn, bad⟩ := std_overspill (k := 1)
    (fun n => ¬ Reach l.site.K (l.radius b) (Boiler.aof b l.site.g) n 0)
    (fun n hn => ev_not.mpr fun e => h ⟨n, hn.map _, e⟩)
  exact ev_not.mp bad (large g (huge_natCast_iff.mpr hn))

/-! ## Exterior clearance -/

theorem floor (g : Fit l) (hx : Ev (0.119 ≤ rad (sp x) ∧ ‖sp x‖ ≤ 1 / 2)) :
    1 ≲[β] l.radius b x := by
  by_contra h
  obtain ⟨_, _, v, -⟩ := locate g (hx.right.mono fun h => h.trans (by norm_num)) h
  obtain ⟨_, ⟨v, g⟩, k⟩ := ((v.and g.good).and hx.left).exists_point
  exact (v.central g).not_ge (le_trans (by norm_num) k)

theorem cuff (g : Fit l) {B : Hy House.Box}
    (h : Ev (l.site.way.Centered B.δ)) : House.Brick.Cuff B l.radius := by
  intro b x hx
  by_contra e
  obtain ⟨i, _, v, -⟩ := locate g (hx.mono fun k =>
    (norm_le_rad _).trans (k.2.trans (by norm_num))) e
  obtain ⟨_, ⟨v, g⟩, h, k⟩ := ((v.and g.good).and (h.and hx)).exists_point
  linarith only [h i v.has _ (v.tile g), k.1, rad_nonneg (sp x)]

end Rail

open Ultra

public theorem radii : Radii where
  box _ h _ _ _ := Rail.box h.rig
  lane _ h _ _ _ _ := Rail.lane h.rig
  ok w h :=
    { weight := fun b =>
        (h.climate.rig.good.and w.toLoc.huge.pos).mono fun p => Rail.weight p.1 p.2
      reach := fun b => by
        obtain ⟨B, hB, k⟩ := Rail.reaches h.climate.rig (b := b)
        exact ⟨B, 0, hB, by ugrow [], k⟩
      floor := fun _ _ => Rail.floor h.climate.rig }
  cuff _ h := Rail.cuff h.climate.rig h.clear

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.radii

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
