module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solar
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-!
# Increment comparison

A proximal argument compares Busemann increments when the direction is
replaced by its grades, on bounded balls near a long grade-separator ray.
This file is single-space (single array, single specialization); we use
just a generic asymptotic separation hypothesis and bounded defects.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.CAT Set _root_.Filter Filter Topology

namespace BSD.CAT.Direction

variable {Y : Type*} [MetricSpace Y] [CAT0 Y] (D E : Direction Y)

private theorem diff_bus_le (o p : Y) {t : ℝ} (ht : 0 < t) :
    t * (D.bus o p - E.bus o p) ≤
      dist p o * dist (D.flow o t) (E.flow o t) + dist p o ^ 2 / 2 := by
  have h := D.bus_le_q o p ht
  rw [q, le_div_iff₀ (by positivity)] at h
  have k := quad p o (D.flow o t) (E.flow o t)
  rw [D.dist_flow o ht.le, E.dist_flow o ht.le] at k
  linarith only [h, k, E.prox o p ht.le]

/-- Finite-time comparison, especially when the directions from o are
too far out to control, but their flows at concrete times are close. -/
theorem abs_diff_bus (o p : Y) {t : ℝ} (ht : 0 < t) :
    t * |D.bus o p - E.bus o p| ≤
      dist p o * dist (D.flow o t) (E.flow o t) + dist p o ^ 2 / 2 := by
  rcases le_total 0 (D.bus o p - E.bus o p) with h|h
  · rw [abs_of_nonneg h]
    exact diff_bus_le D E o p ht
  · rw [abs_of_nonpos h, neg_sub, dist_comm (D.flow ..)]
    exact diff_bus_le E D o p ht

variable {ι : Type*} {l : Filter ι}

/-- Compare increments on bounded balls drifting to infinity. The sublinear
estimate on discrepancy of flows is only needed at fixed times first, as a
limsup on the drifting parameters. -/
theorem diff_bus_tendsto (o p : ι → Y) {r : ℝ}
    (hr : ∀ᶠ i in l, dist (p i) (o i) ≤ r)
    {C : ℝ} (h : ∀ u : ℝ, 1 ≤ u → ∀ᶠ i in l,
      dist (D.flow (o i) (u^2)) (E.flow (o i) (u^2)) ≤ C*u) :
    Tendsto (fun i => D.bus (o i) (p i) - E.bus (o i) (p i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨u, hu⟩ := exists_gt (max 1 ((r*C+r^2/2)/ε))
  obtain ⟨hu, hu'⟩ := max_lt_iff.mp hu
  rw [div_lt_iff₀ hε] at hu'
  have up := zero_lt_one.trans hu
  filter_upwards [hr,h u hu.le] with i hr hi
  rw [Real.dist_eq, sub_zero]
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos up)).mp
  apply (abs_diff_bus D E _ _ (sq_pos_of_pos up)).trans_lt
  have hrsq := pow_le_pow_left₀ dist_nonneg hr 2
  linarith only [hrsq,mul_le_mul hr hi dist_nonneg (dist_nonneg.trans hr),
    mul_lt_mul_of_pos_left hu' up,mul_le_mul_of_nonneg_left hu.le (sq_nonneg r)]

end BSD.CAT.Direction

namespace BSD.H2.Solar

variable {X Y : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
    [CAT0 X] [IsCone X]
    [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
    (R : Solar X Y)

/-- Along the square mesh the proximal error is O(u). -/
theorem flow_error_sq_time {x m : X} {C : ℝ} (hc : R.defect x m ≤ C)
    {u : ℝ} (hu : 0 ≤ u) :
    dist ((R.dir x).flow (R m) (u^2)) (R (plus m (scale (u^2) x))) ≤ (C+1)*u := by
  have hC := (R.defect_nonneg ..).trans hc
  refine le_of_sq_le_sq ((R.flow_error (sq_nonneg u) x m).trans ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg u),sq_nonneg u,sq_nonneg (C*u)]

variable {ι : Type*} {l : Filter ι}

/-- If generic-distinct directions x and y flow into proximity after long
base drift, and local defects there remain bounded, their local charge
increments on each bounded ball become asymptotically indistinguishable. -/
theorem increment {x y : X} {m : ι → X}
    (sep : ∀ L : ℝ, 0 ≤ L → Tendsto
      (fun i => dist (plus (m i) (scale L x)) (plus (m i) (scale L y))) l (𝓝 0))
    {C₁ C₂ : ℝ}
    (hx : ∀ᶠ i in l, R.defect x (m i) ≤ C₁)
    (hy : ∀ᶠ i in l, R.defect y (m i) ≤ C₂)
    {p : ι → Y} {r : ℝ}
    (hr : ∀ᶠ i in l, dist (p i) (R (m i)) ≤ r) :
    Tendsto (fun i => (R.J x (p i) - R.J x (R (m i))) -
                      (R.J y (p i) - R.J y (R (m i)))) l (𝓝 0) := by
  have step (u : ℝ) (hu : 1 ≤ u) : ∀ᶠ i in l,
      dist ((R.dir y).flow (R (m i)) (u^2)) ((R.dir x).flow (R (m i)) (u^2)) ≤
        (C₁+C₂+3)*u := by
    filter_upwards [hx,hy,(tendsto_order.mp (sep (u^2) (sq_nonneg u))).2 1 zero_lt_one]
      with i hx hy hi
    have up := zero_le_one.trans hu
    have a := R.flow_error_sq_time hx up
    have b := R.flow_error_sq_time hy up
    rw [dist_comm] at b
    rw [dist_comm]
    apply (dist_triangle4 _ _ _ _).trans
    apply (add_le_add (add_le_add a ((R.dist_le ..).trans hi.le)) b).trans
    linarith only [hu]
  apply ((R.dir y).diff_bus_tendsto (R.dir x) _ _ hr step).congr
  intro i
  rw [R.J_def, R.J_def, R.J_def, R.J_def,
    ← (R.dir y).bus_sub 0 (p i), ← (R.dir x).bus_sub 0 (p i)]
  ring

theorem pair_increment [CompleteSpace X] {x y : X} {m : ι → X}
    (sep : ∀ L : ℝ, 0 ≤ L → Tendsto
      (fun i => dist (plus (m i) (scale L x)) (plus (m i) (scale L y))) l (𝓝 0))
    {p : ι → X} {r : ℝ}
    (hr : ∀ᶠ i in l, dist (p i) (m i) ≤ r) :
    Tendsto (fun i => (pair x (p i) - pair x (m i)) -
                      (pair y (p i) - pair y (m i))) l (𝓝 0) := by
  simpa using (id X).increment sep (C₁:=0) (C₂:=0)
    (by simp [defect]) (by simp [defect]) hr

theorem defect_increment [CompleteSpace X] {x y : X} {m : ι → X}
    (sep : ∀ L : ℝ, 0 ≤ L → Tendsto
      (fun i => dist (plus (m i) (scale L x)) (plus (m i) (scale L y))) l (𝓝 0))
    {C₁ C₂ : ℝ}
    (hx : ∀ᶠ i in l, R.defect x (m i) ≤ C₁)
    (hy : ∀ᶠ i in l, R.defect y (m i) ≤ C₂)
    {p : ι → X} {r : ℝ}
    (hr : ∀ᶠ i in l, dist (p i) (m i) ≤ r) :
    Tendsto (fun i => (R.defect x (p i) - R.defect x (m i)) -
                      (R.defect y (p i) - R.defect y (m i))) l (𝓝 0) := by
  have hr' : ∀ᶠ i in l, dist (R (p i)) (R (m i)) ≤ r :=
    hr.mono fun _ e => (R.dist_le ..).trans e
  have h := (R.increment sep hx hy hr').sub (pair_increment sep hr)
  rw [sub_zero] at h
  exact h.congr fun i => by unfold defect; ring

/-- Lower slope along a parallel local ray, via concavity and generic
pairing lower bound. -/
theorem J_along {p : ℝ → Y} {v : ℝ} (ray : Ray p v)
    {d : X} {r : ℝ}
    (hr : ∀ᶠ t in atTop, dist (p t) (R (scale t d)) ≤ r)
    (x : X) {s : ℝ} (hs : 0 ≤ s) :
    R.J x (p 0) + s * pair x d ≤ R.J x (p s) := by
  have a : Tendsto (fun t : ℝ => s/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lim := ((((a.const_sub 1).mul_const (R.J x (p 0))).add_const
    (s*pair x d))).sub (a.mul_const (dist 0 x * r))
  rw [sub_zero, one_mul, zero_mul, sub_zero] at lim
  apply le_of_tendsto lim
  filter_upwards [hr,eventually_gt_atTop s] with t ht h
  rw [(ray.radial_div hs h.le).eq_mix (in_div hs h.le)]
  apply le_trans _ (R.J_mix (in_div hs h.le) ..)
  rw [add_sub_assoc]
  apply add_le_add le_rfl
  have hp := hs.trans_lt h
  rw [show s * pair x d = (s/t) * (t * pair x d) from by
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'], ← mul_sub, ← pair_scale_right hp.le]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hs hp.le)
  have l := (abs_le.mp (R.J_sub_right x (p t) (R (scale t d)))).1
  linarith only [l, R.pair_le_map x (scale t d),
    mul_le_mul_of_nonneg_left ht (dist_nonneg (x:=0) (y:=x))]

theorem J_flow_lower (d x : X) (z : Y) {s : ℝ} (hs : 0 ≤ s) :
    R.J x z + s * pair x d ≤ R.J x ((R.dir d).flow z s) := by
  have h := R.J_along ((R.dir d).ray z) (d:=d) (r:=dist z 0)
    (Eventually.of_forall fun t => by simpa using (R.dir d).short z 0 t) x hs
  rwa [Direction.flow_zero] at h

theorem mono_defect_scale (x d : X) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    R.defect x (scale s d) ≤ R.defect x (scale t d) := by
  unfold defect
  rw [pair_scale_right hs,pair_scale_right (hs.trans ht),← R.dir_flow,← R.dir_flow]
  have h := R.J_flow_lower d x ((R.dir d).flow 0 s) (sub_nonneg.mpr ht)
  rw [← Direction.flow_add _ _ hs (sub_nonneg.mpr ht), add_sub_cancel] at h
  linarith only [h]

theorem defect_scale_limit {x d : X} {C : ℝ}
    (h : ∀ t, 0 ≤ t → R.defect x (scale t d) ≤ C) :
    ∃ c, Tendsto (fun t => R.defect x (scale t d)) atTop (𝓝 c) :=
  convergence_mono (fun _ hs _ ht => R.mono_defect_scale x d hs.le ht)
    (fun t ht => h t ht.le)

/-! ## Additional flow estimates for transverse recentering -/

/-- One step towards x from the moving base on the ray d. -/
@[expose] def step (d : X) (t : ℝ) (x : X) : Y :=
  (R.dir x).flow (R (scale t d)) 1

theorem step_prox (d : X) (t : ℝ) (x : X) (z : Y) :
    dist z (R.step d t x) ^ 2 ≤
      dist z (R (scale t d)) ^ 2 + dist 0 x ^ 2 +
        2 * (R.J x (R (scale t d)) - R.J x z) := by
  apply ((R.dir x).prox _ _ zero_le_one).trans
  rw [R.dir_speed,R.J_def,R.J_def,← (R.dir x).bus_sub 0 z]
  exact le_of_eq (by ring)

theorem step_proj (d x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (R (scale s d)) (R.step d t x) ^ 2 ≤
      (s-t)^2 * dist 0 d ^ 2 + dist 0 x ^ 2 - 2 * (s-t) * pair x d +
        2 * (R.defect x (scale t d) - R.defect x (scale s d)) := by
  apply (R.step_prox ..).trans
  rw [R.ray d hs ht, mul_pow, sq_abs, defect, defect,
    pair_scale_right hs,pair_scale_right ht]
  exact le_of_eq (by ring)

theorem step_continue (d x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    dist ((R.dir d).flow (R.step d s x) (t-s)) (R.step d t x) ^ 2 ≤
      2 * (R.defect x (scale t d) - R.defect x (scale s d)) := by
  have a : dist ((R.dir d).flow (R.step d s x) (t-s)) (R (scale t d)) ≤ dist 0 x := by
    have h := (R.dir d).short ((R.dir d).flow 0 s) (R.step d s x) (t-s)
    rw [← Direction.flow_add _ _ hs (sub_nonneg.mpr ht), add_sub_cancel,
      R.dir_flow,R.dir_flow,step,Direction.dist_flow_one,R.dir_speed] at h
    rw [dist_comm]
    exact h
  have b : R.J x (R.step d s x) = R.J x (R (scale s d)) + dist 0 x ^ 2 := by
    rw [R.J_def,step,R.J_def,Direction.bus_flow _ _ _ zero_le_one,R.dir_speed]
    ring
  have c := R.J_flow_lower d x (R.step d s x) (sub_nonneg.mpr ht)
  apply (R.step_prox ..).trans
  rw [defect,defect,pair_scale_right hs,pair_scale_right (hs.trans ht)]
  linarith only [b,c,pow_le_pow_left₀ dist_nonneg a 2]

theorem step_contract {d x y : X} {C₁ C₂ : ℝ}
    (hx : ∀ᶠ t in atTop, R.defect x (scale t d) ≤ C₁)
    (hy : ∀ᶠ t in atTop, R.defect y (scale t d) ≤ C₂)
    {s ε : ℝ} (hs : 0 ≤ s) (he : 0 < ε) :
    ∀ᶠ t in atTop, dist (R.step d t x) (R.step d t y) ≤
      dist (plus x (scale s d)) (plus y (scale s d)) + ε := by
  obtain ⟨u,hu⟩ := exists_gt (max 1 ((C₁+C₂+2)/ε))
  obtain ⟨hu,hu'⟩ := max_lt_iff.mp hu
  rw [div_lt_iff₀ he] at hu'
  have up := zero_lt_one.trans hu
  have hL : 1 ≤ u^2 := one_le_pow₀ hu.le
  filter_upwards [eventually_ge_atTop (s*u^2),hx,hy] with t ht hx hy
  have hD : dist (plus (scale t d) (scale (u^2) x)) (plus (scale t d) (scale (u^2) y))
      ≤ u^2 * dist (plus x (scale s d)) (plus y (scale s d)) := by
    rw [← dist_scale_scale (sq_nonneg u), scale_plus,scale_plus,
      scale_scale (sq_nonneg u) hs,mul_comm (u^2) s, plus_comm (scale t d),
      plus_comm (scale t d)]
    have a := (asDir d).short ((asDir d).flow (scale (u^2) x) (s*u^2))
      ((asDir d).flow (scale (u^2) y) (s*u^2)) (t-s*u^2)
    have hs' := mul_nonneg hs (sq_nonneg u)
    have ht' := sub_nonneg.mpr ht
    rw [← Direction.flow_add _ _ hs' ht', ← Direction.flow_add _ _ hs' ht',
      add_sub_cancel] at a
    exact a
  have h := (R.dir x).dist_div_mono (R.dir y) (R (scale t d)) zero_lt_one hL
  rw [div_one] at h
  apply h.trans
  rw [div_le_iff₀' (sq_pos_of_pos up)]
  have b := R.flow_error_sq_time hy up.le
  rw [dist_comm] at b
  apply (dist_triangle4 _ _ _ _).trans
  apply (add_le_add (add_le_add (R.flow_error_sq_time hx up.le)
    ((R.dist_le ..).trans hD)) b).trans
  linarith only [mul_lt_mul_of_pos_left hu' up]

end BSD.H2.Solar

end OAI.NumberTheory.BirchSwinnertonDyer
