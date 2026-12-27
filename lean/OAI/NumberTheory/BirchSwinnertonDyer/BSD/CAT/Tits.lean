module

public import OAI.NumberTheory.BirchSwinnertonDyer.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open Set _root_.Filter Filter Topology

/-! # The metric cone of directions of a complete CAT(0) space

We prove directly that geodesic combinations of rays are sublinearly close to
rays. Thus squared distance comparison passes to directions. Dilations are
reparametrizations. The slope and moving-basepoint limit formulas are deduced
using quantitative control of Busemann functions.
-/

variable {X : Type*} [MetricSpace X]
variable {D E : Direction X} {v w : ℝ → X}

/-- The direction D tracks the path v with sublinear error. -/
def Tracks (D : Direction X) (v : ℝ → X) : Prop :=
  ∀ x, Tendsto (fun t => dist (v t) (D.flow x t) / t) atTop (𝓝 0)

theorem Tracks.of (x : X)
    (h : Tendsto (fun t => dist (v t) (D.flow x t) / t) atTop (𝓝 0)) :
    Tracks D v := by
  intro y
  refine slope_eq h (C:=dist x y) (Eventually.of_forall fun t => ?_)
  rw [dist_comm (v t), dist_comm (v t)]
  exact (abs_dist_sub_le ..).trans (D.short ..)

theorem Direction.tracks (D : Direction X) (x : X) : Tracks D (D.flow x) :=
  Tracks.of x (by simp)

theorem tracks_const (x : X) : Tracks 0 (fun _ => x) :=
  Direction.tracks 0 x

theorem squeeze_slope {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, dist (v t) (w t) / t ≤ g t) :
    Tendsto (fun t => dist (v t) (w t) / t) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ h hg
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using div_nonneg dist_nonneg ht

theorem Tracks.close (hv : Tracks D v)
    (h : Tendsto (fun t => dist (v t) (w t) / t) atTop (𝓝 0)) : Tracks D w := by
  intro x
  have hu := h.add (hv x)
  rw [add_zero] at hu
  apply squeeze_slope hu
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← add_div, dist_comm (v t) (w t)]
  exact div_le_div_of_nonneg_right (dist_triangle ..) ht

section
variable [Busemann X]

theorem ApproxRay.tracks [CompleteSpace X] {o : X} (hv : ApproxRay o v) :
    Tracks hv.dir v := hv.capture

variable [Nonempty X]

theorem Tracks.dist_lim (hv : Tracks D v) (hw : Tracks E w) :
    Tendsto (fun t => dist (v t) (w t) / t) atTop (𝓝 (dist D E)) := by
  let x := v 0
  apply (Direction.dist_lim D E x x).congr_dist
  have hu := (hv x).add (hw x)
  rw [add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg ht, ← add_div]
  exact div_le_div_of_nonneg_right (Direction.dist_perturb ..) ht

theorem Tracks.unique (hv : Tracks D v) (he : Tracks E v) : D = E := by
  exact dist_eq_zero.mp (tendsto_nhds_unique (hv.dist_lim he) (by simp))

end

theorem ApproxRay.closed [Busemann X] {o : X}
    (h : ∀ ε > 0, ∃ w : ℝ → X, ApproxRay o w ∧
      ∀ᶠ t in atTop, dist (v t) (w t) / t ≤ ε) :
    ApproxRay o v := by
  intro ε hε
  have hp : 0 < ε/3 := by linarith
  obtain ⟨w,hw,he⟩ := h _ hp
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  filter_upwards [hw _ hp, eventually_ge_atTop r, eventually_gt_atTop (0:ℝ)]
    with s h hs hs' t ht
  have ht' := hs'.trans_le ht
  calc
    _ ≤ (dist (v s) (w s) + (dist (w s) (mix (s/t) o (w t)) +
        (s/t) * dist (w t) (v t))) / s :=
      div_le_div_of_nonneg_right ((dist_triangle ..).trans (add_le_add le_rfl
        ((dist_triangle ..).trans (add_le_add le_rfl (dist_mix_right_le (in_div hs'.le ht) ..)))))
        hs'.le
    _ < _ := by
      rw [add_div, add_div, dist_comm (w t), show s/t * dist (v t) (w t) / s =
        dist (v t) (w t) / t by field_simp]
      linarith only [hr s hs, hr t (hs.trans ht), h t ht]

theorem Tracks.approx [Busemann X] (hv : Tracks D v) (o : X) : ApproxRay o v :=
  ApproxRay.closed fun _ hε => ⟨D.flow o, (D.ray o).approx.rebase o,
    ((hv o).eventually (gt_mem_nhds hε)).mono fun _ h => le_of_lt h⟩

namespace Direction

variable [CAT0 X] [Nonempty X]

omit [Nonempty X] in
private theorem mix_gap {r : ℝ} (hr : r ∈ Icc 0 1) (z a b : X) {L : ℝ}
    (ha : dist z a ≤ r*L) (hb : dist z b ≤ (1-r)*L) :
    dist (mix r a b) z ^ 2 ≤ r*(1-r) * (L^2 - dist a b ^ 2) := by
  rw [dist_comm]
  refine (dist_mix_sq_le hr ..).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ha 2) (in_flip hr).1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hb 2) hr.1]

theorem approx_mix (D E : Direction X) (o : X) {r : ℝ} (hr : r ∈ Icc 0 1) :
    ApproxRay o (fun t => mix r (D.flow o t) (E.flow o t)) := by
  apply ApproxRay.of_cost (fun t => r*(1-r) * (dist (D.flow o t) (E.flow o t)/t)^2)
    (C:=r*(1-r) * dist D E ^ 2)
  · intro t ht
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg dist_nonneg ht.le)
      ((div_le_iff₀' ht).mpr (dist_flow_le D E o ht.le)) 2)
      (in_mul hr (in_flip hr)).1
  intro s hs t ht
  have hst := in_div hs.le ht
  have ht' := hs.trans_le ht
  rw [div_pow, div_le_iff₀ (pow_pos hs 2)]
  refine (mix_gap hr _ _ _ (L:=s/t * dist (D.flow o t) (E.flow o t)) ?_ ?_).trans ?_
  · rw [(D.flow_radial_div o hs.le ht).eq_mix hst]
    refine (dist_mix_right_le hst ..).trans ?_
    rw [dist_comm, dist_mix_left hr, mul_left_comm]
  · rw [(E.flow_radial_div o hs.le ht).eq_mix hst]
    refine (dist_mix_right_le hst ..).trans ?_
    rw [dist_mix_right hr, mul_left_comm]
  · exact le_of_eq (by field_simp)


instance [CompleteSpace X] : CAT0 (Direction X) where
  exists_strong {r} hr D E := by
    let o : X := Classical.ofNonempty
    have hm := (approx_mix D E o hr).tracks
    refine ⟨_, fun F => le_of_tendsto_of_tendsto' (((F.tracks o).dist_lim hm).pow 2)
      (((((dist_lim F D o o).pow 2).const_mul (1-r)).add
        (((dist_lim F E o o).pow 2).const_mul r)).sub
        (((dist_lim D E o o).pow 2).const_mul (r*(1-r)))) ?_⟩
    intro t
    simp only [div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (dist_mix_sq_le hr ..) (sq_nonneg _)

theorem tracks_mix [CompleteSpace X] (D E : Direction X) (o : X) {r : ℝ} (hr : r ∈ Icc 0 1) :
    Tracks (mix r D E) (fun t => mix r (D.flow o t) (E.flow o t)) := by
  have hm := approx_mix D E o hr
  have h : IsMix r D E hm.dir := by
    constructor
    · apply le_of_tendsto_of_tendsto' ((D.tracks o).dist_lim hm.tracks)
        ((dist_lim D E o o).const_mul r)
      intro t
      rw [dist_mix_left hr, mul_div_assoc]
    · apply le_of_tendsto_of_tendsto' (hm.tracks.dist_lim (E.tracks o))
        ((dist_lim D E o o).const_mul (1-r))
      intro t
      rw [dist_mix_right hr, mul_div_assoc]
  rw [← h.eq_mix hr]
  exact hm.tracks

/-- Rescale the speed, without completeness. Use `scale` for a complete CAT(0) space. -/
def stretch (s : ℝ) (D : Direction X) : Direction X where
  flow x t := D.flow x (max s 0 * t)
  speed := max s 0 * D.speed
  ray x := by
    have hs := le_max_right s 0
    intro t u ht hu
    rw [D.ray x (mul_nonneg hs ht) (mul_nonneg hs hu),
      ← mul_sub, abs_mul, abs_of_nonneg hs]
    ring
  start _ _ ht := D.start _ (mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) ht)
  short x y t := D.short x y _

omit [CAT0 X] [Nonempty X] in
theorem stretch_flow (D : Direction X) {s : ℝ} (hs : 0 ≤ s) (x : X) (t : ℝ) :
    (stretch s D).flow x t = D.flow x (s*t) := by
  simp [stretch, max_eq_left hs]

@[simp] theorem stretch_zero (D : Direction X) : stretch 0 D = 0 := by
  rw [← speed_eq_zero]
  simp [stretch]

theorem dilations_stretch : Dilations (stretch (X:=X)) where
  zero := stretch_zero
  one D := by
    refine Direction.ext _ _ Classical.ofNonempty fun t _ => ?_
    rw [stretch_flow _ zero_le_one, one_mul]
  ray D := by
    intro s t hs ht
    let x : X := Classical.ofNonempty
    apply tendsto_nhds_unique (dist_lim (stretch s D) (stretch t D) x x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    rw [stretch_flow _ hs, stretch_flow _ ht, zero_dist,
      D.ray x (mul_nonneg hs hu.le) (mul_nonneg ht hu.le),
      ← sub_mul, abs_mul, abs_of_nonneg hu.le]
    field_simp
  dist_eq {s} hs D E := by
    rcases hs.eq_or_lt with rfl|hs
    · simp
    let x : X := Classical.ofNonempty
    apply tendsto_nhds_unique (dist_lim (stretch s D) (stretch s E) x x)
    apply (((dist_lim D E x x).comp (tendsto_id.const_mul_atTop hs)).const_mul s).congr
    intro t
    simp only [Function.comp_apply, id_eq, stretch_flow _ hs.le]
    rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hs.ne']

variable [CompleteSpace X]

instance : IsCone (Direction X) where
  exists_dilations := ⟨_, dilations_stretch⟩

theorem scale_flow (D : Direction X) {s : ℝ} (hs : 0 ≤ s) (x : X) (t : ℝ) :
    (scale s D).flow x t = D.flow x (s*t) := by
  rw [← dilations_stretch.eq_scale hs, stretch_flow _ hs]

theorem scale_speed (D : Direction X) {s : ℝ} (hs : 0 ≤ s) :
    (scale s D).speed = s * D.speed := by
  simpa using dist_zero_scale hs D

theorem bus_scale (D : Direction X) {s : ℝ} (hs : 0 ≤ s) (x y : X) :
    (scale s D).bus x y = s * D.bus x y := by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  apply tendsto_nhds_unique ((scale s D).q_lim x y)
  apply (((D.q_lim x y).comp (tendsto_id.const_mul_atTop hs)).const_mul s).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [q, Function.comp_apply, id_eq, scale_flow _ hs.le, scale_speed _ hs.le]
  field_simp

end Direction

variable [CAT0 X] [Nonempty X] [CompleteSpace X]

theorem Tracks.mix (hv : Tracks D v) (hw : Tracks E w) (r : ℝ) :
    Tracks (mix r D E) (fun t => mix r (v t) (w t)) := by
  let o := v 0
  rw [← mix_clip]
  apply (Direction.tracks_mix D E o (clip_mem r)).close
  have h := ((hv o).const_mul (1 - clip r)).add ((hw o).const_mul (clip r))
  rw [mul_zero, mul_zero, add_zero] at h
  apply squeeze_slope h
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [dist_comm, ← mix_clip r, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (dist_mix_mix_le (clip_mem r) ..) ht

theorem Tracks.scale (hv : Tracks D v) {s : ℝ} (hs : 0 ≤ s) :
    Tracks (scale s D) (fun t => v (s*t)) := by
  rcases hs.eq_or_lt with rfl|hs
  · simpa using tracks_const (v 0)
  intro x
  have h := ((hv x).comp (tendsto_id.const_mul_atTop hs)).const_mul s
  rw [mul_zero] at h
  apply h.congr
  intro t
  simp only [Function.comp_apply, id_eq, D.scale_flow hs.le]
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hs.ne']

theorem Tracks.bus_lim (hv : Tracks E v) (D : Direction X) (o : X) :
    Tendsto (fun t => D.bus o (v t) / t) atTop (𝓝 (-pair E D)) := by
  have h : Tendsto (fun t => ((t:ℝ)⁻¹^2 * t) * D.bus o (v t)) atTop
      (𝓝 ((asDir D).bus 0 E)) := by
    refine (asDir D).bus_zoom_lim 0 E (b:=v) (eventually_gt_atTop (0:ℝ)) ?_ ?_
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [asDir_speed, Direction.zero_dist, inv_mul_cancel_left₀ ht.ne']
    · intro s hs
      rw [asDir_flow, plus_zero_left]
      apply (hv.dist_lim ((CAT.scale s D).tracks o)).congr
      intro t
      rw [D.scale_flow hs, mul_comm s t, inv_mul_eq_div]
  rw [asDir_bus] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  field_simp

theorem Direction.bus_slope (D E : Direction X) (x : X) :
    Tendsto (fun t => D.bus x (E.flow x t) / t) atTop (𝓝 (-pair E D)) :=
  (E.tracks x).bus_lim D x

/-- Moving a basepoint along an asymptotic ray adds directions. -/
theorem Tracks.flow (hv : Tracks D v) (E : Direction X) :
    Tracks (plus D E) (fun t => E.flow (v t) t) := by
  intro x
  let w := (plus D E).flow x
  have hw : Tracks (plus D E) w := (plus D E).tracks x
  have hi : Tendsto (fun t => (dist (v t) (w t) / t)^2 +
      2 * (E.bus x (w t) / t - E.bus x (v t) / t) + E.speed^2) atTop (𝓝 0) := by
    have h := (((hv.dist_lim hw).pow 2).add
      (((hw.bus_lim E x).sub (hv.bus_lim E x)).const_mul 2)).add_const (E.speed^2)
    rw [dist_plus, Direction.zero_dist, pair_comm (plus D E), plus_comm D E,
      pair_plus_same, Direction.zero_dist, pair_comm E D] at h
    convert h using 2
    ring
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact ha.trans_le (div_nonneg dist_nonneg ht)
  · intro ε hε
    filter_upwards [(tendsto_order.mp hi).2 _ (pow_pos hε 2),
      eventually_gt_atTop (0:ℝ)] with t h ht
    apply (sq_lt_sq₀ (div_nonneg dist_nonneg ht.le) hε.le).mp
    refine lt_of_le_of_lt ?_ h
    rw [← sub_div, Direction.bus_sub, div_pow, div_le_iff₀ (pow_pos ht 2),
      dist_comm]
    refine (E.prox (v t) (w t) ht.le).trans (le_of_eq ?_)
    rw [dist_comm]
    field_simp

theorem Direction.rescaling (D E F : Direction X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => dist (E.flow (D.flow x t) (ε*t)) (F.flow (D.flow x t) (ε*t)) / (ε*t))
      atTop (𝓝 (dist (plus (scale ε⁻¹ D) E) (plus (scale ε⁻¹ D) F))) := by
  have hd := (scale ε⁻¹ D).tracks x
  apply (((hd.flow E).dist_lim (hd.flow F)).comp (tendsto_id.const_mul_atTop hε)).congr
  intro t
  simp only [Function.comp_apply, id_eq, D.scale_flow (inv_nonneg.mpr hε.le),
    inv_mul_cancel_left₀ hε.ne']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
