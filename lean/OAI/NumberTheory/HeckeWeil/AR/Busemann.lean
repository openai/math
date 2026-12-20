module

public import OAI.NumberTheory.HeckeWeil.AR.Flow

/-!
# Velocity-scaled Busemann pairing

Both sides of the approximation are useful:

* `dist_sq_flow_le`: variational inequality
* `le_dist_sq_flow`: reverse with quadratic slack.

`tendsto_sub_of_flow` transfers Busemann differences between spaces.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval

section
variable {X : Type*} [Cat X] (D : Tits X) {s t : ℝ}

lemma pair_apply_anti (x : X) (hs : 0 < s) (hst : s ≤ t) :
    pair (D t) x / t ≤ pair (D s) x / s := by
  have h := chord_origin_pair_le (D t) x (fraction s t)
  rw [D.chord_fraction hs.le hst, fraction_eq hs.le hst] at h
  rw [le_div_iff₀ hs, mul_comm]
  exact (show s * (pair (D t) x / t) = s / t * pair (D t) x by ring).le.trans h

private lemma tendsto_rayPair_both (x : X) :
    Tendsto (fun t : ℝ => (size (D t) ^ 2 - dist (D t) x ^ 2) / (2 * t))
      atTop (𝓝 (rayPair D x)) ∧
    Tendsto (fun t : ℝ => pair (D t) x / t)
      atTop (𝓝 (rayPair D x)) := by
  let f (t : ℝ) := pair (D (max 1 t)) x / max 1 t
  have h1 (t : ℝ) : 0 < max 1 t := zero_lt_one.trans_le (le_max_left ..)
  have hf : Tendsto (fun t : ℝ => pair (D t) x / t) atTop (𝓝 (⨅ t, f t)) := by
    refine (tendsto_atTop_ciInf (f := f) (fun s t h =>
      pair_apply_anti D x (h1 s) (max_le_max le_rfl h)) ?_).congr'
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht => by simp [f, ht])
    refine ⟨-(size (D 1) * size x), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h := (abs_le.mp (abs_pair_le (D (max 1 t)) x)).1
    rw [D.size_apply (h1 t).le] at h
    exact (le_div_iff₀ (h1 t)).mpr (by linarith)
  have hg : Tendsto (fun t : ℝ => (size (D t) ^ 2 - dist (D t) x ^ 2) / (2 * t))
      atTop (𝓝 (⨅ t, f t)) := by
    have h := hf.sub ((tendsto_const_nhds (x := size x ^ 2 / 2)).div_atTop tendsto_id)
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    dsimp
    rw [pair, mul_comm 2 t, div_mul_eq_div_div]
    ring
  rw [rayPair, hg.limUnder_eq]
  exact ⟨hg, hf⟩

lemma tendsto_rayPair (x : X) :
    Tendsto (fun t : ℝ => (size (D t) ^ 2 - dist (D t) x ^ 2) / (2 * t))
      atTop (𝓝 (rayPair D x)) :=
  (tendsto_rayPair_both D x).1

lemma tendsto_pair_apply (x : X) :
    Tendsto (fun t : ℝ => pair (D t) x / t)
      atTop (𝓝 (rayPair D x)) :=
  (tendsto_rayPair_both D x).2

lemma abs_rayPair_sub (x y : X) :
    |rayPair D x - rayPair D y| ≤ size (D 1) * dist x y := by
  apply le_of_tendsto (((tendsto_pair_apply D x).sub (tendsto_pair_apply D y)).abs)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht, mul_comm _ t,
    ← mul_assoc, ← D.size_apply ht.le]
  exact abs_pair_sub_right ..

lemma continuous_rayPair : Continuous (rayPair D) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, size_nonneg (D 1)⟩)
    (fun x y => by rw [Real.dist_eq]; exact abs_rayPair_sub D x y)).continuous

lemma rayPair_chord (x y : X) (u : I) :
    (1 - (u : ℝ)) * rayPair D x + u * rayPair D y ≤ rayPair D (chord x y u) := by
  apply le_of_tendsto_of_tendsto
    (((tendsto_rayPair ..).const_mul _).add ((tendsto_rayPair ..).const_mul _))
    (tendsto_rayPair ..)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [cn x y u (D t), mul_nonneg (mul_nonneg
    (sub_nonneg.mpr u.property.2) u.property.1) (sq_nonneg (dist x y))]

lemma rayPair_self (hs : 0 ≤ s) : rayPair D (D s) = s * size (D 1) ^ 2 := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pair_apply ..) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [pair, D.size_apply ht.le, D.size_apply hs, D.dist_apply ht.le hs,
    mul_pow |t - s|, sq_abs, div_eq_iff ht.ne']
  ring

@[simp] lemma rayPair_origin : rayPair D 0 = 0 := by simpa using rayPair_self D le_rfl

lemma abs_rayPair (x : X) : |rayPair D x| ≤ size (D 1) * size x := by
  simpa [dist_origin] using abs_rayPair_sub D x 0

/-- Flow increment controlled by values on the ray. -/
lemma rayPair_flow_ge (E : Tits X) {p : ℝ}
    (h : ∀ᶠ t in atTop, t * p ≤ rayPair D (E t))
    (x : X) (hs : 0 ≤ s) :
    rayPair D x + s * p ≤ rayPair D (flow E x s) := by
  have h₁ := (((tendsto_fraction s).const_sub 1).mul_const (rayPair D x)).add_const (s * p)
  rw [sub_zero, one_mul] at h₁
  apply le_of_tendsto_of_tendsto h₁
    ((continuous_rayPair D).tendsto _ |>.comp (tendsto_flow ..))
  filter_upwards [eventually_ge_atTop s, h] with t ht he
  apply le_trans _ (rayPair_chord ..)
  exact add_le_add le_rfl ((show s * p = (fraction s t : ℝ) * (t * p) by
    rw [← mul_assoc, fraction_mul hs ht]).le.trans
      (mul_le_mul_of_nonneg_left he (fraction s t).property.1))

lemma rayPair_flow (x : X) (hs : 0 ≤ s) :
    rayPair D (flow D x s) = rayPair D x + s * size (D 1) ^ 2 := by
  refine le_antisymm ?_ (rayPair_flow_ge D D
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (rayPair_self D ht).ge) x hs)
  have h := (abs_le.mp (abs_rayPair_sub D (flow D x s) x)).2
  rw [dist_flow_self D x hs] at h
  linarith

/-- Variational inequality: how far moving toward D leaves us from a test
point y, controlled by Busemann difference. Just CN in the limit. -/
lemma dist_sq_flow_le (x y : X) (hs : 0 ≤ s) :
    dist (flow D x s) y ^ 2 ≤
      dist x y ^ 2 + 2 * s * (rayPair D x - rayPair D y) + (s * size (D 1)) ^ 2 := by
  apply le_of_tendsto_of_tendsto
    (((tendsto_flow ..).dist tendsto_const_nhds).pow 2)
    (((((tendsto_rayPair ..).sub (tendsto_rayPair ..)).const_mul _).const_add _).add
      (((D.tendsto_dist_div x).const_mul s).pow 2))
  filter_upwards [eventually_gt_atTop s] with t ht
  rw [dist_comm _ y]
  apply (cn ..).trans
  rw [dist_comm y, dist_comm y, dist_comm x (D t)]
  have h := mul_nonneg (fraction s t).property.1 (sq_nonneg (dist x y))
  rw [fraction_eq hs ht.le] at h ⊢
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  simp only [div_eq_mul_inv] at h ⊢
  linarith

lemma le_dist_sq_flow (x y : X) (hs : 0 ≤ s) :
    2 * s * (rayPair D x - rayPair D y) + (s * size (D 1)) ^ 2 ≤
      dist (flow D x s) y ^ 2 := by
  have h := (abs_le.mp (abs_rayPair_sub D (flow D x s) y)).2
  rw [rayPair_flow D x hs] at h
  linarith [mul_le_mul_of_nonneg_left h hs, sq_nonneg (dist (flow D x s) y - s * size (D 1))]

/-- Two-sided approximation by pairing; uniform on bounded sets. -/
lemma rayPair_sandwich (x : X) (hs : 0 ≤ s) :
    s * rayPair D x ≤ pair (D s) x ∧ pair (D s) x ≤ s * rayPair D x + size x ^ 2 / 2 := by
  have h := dist_sq_flow_le D 0 x hs
  have g := le_dist_sq_flow D 0 x hs
  rw [flow_zero, rayPair_origin] at h g
  rw [dist_origin_left] at h
  rw [pair, D.size_apply hs]
  constructor <;> linarith

end

lemma tendsto_sub_of_flow
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, Cat (X i)]
    {D : ∀ i, Tits (X i)} {x y : ∀ i, X i}
    {Y : Type*} [Cat Y] {E : Tits Y} {a b : Y}
    (hv : Tendsto (fun i => size (D i 1)) l (𝓝 (size (E 1))))
    (hd : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => dist (flow (D i) (x i) t) (y i)) l (𝓝 (dist (flow E a t) b))) :
    Tendsto (fun i => rayPair (D i) (y i) - rayPair (D i) (x i)) l
      (𝓝 (rayPair E b - rayPair E a)) := by
  have hd0 := hd 0 le_rfl
  simp only [flow_time_zero] at hd0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := (dist a b ^ 2 + 2) / ε
  have ht : 0 < t := by unfold t; positivity
  have he : ε * t = dist a b ^ 2 + 2 := by rw [mul_comm, div_mul_cancel₀ _ hε.ne']
  filter_upwards [Metric.tendsto_nhds.mp (((hd t ht.le).pow 2).sub
      ((hv.const_mul t).pow 2)) _ zero_lt_one,
    Metric.tendsto_nhds.mp (hd0.pow 2) _ zero_lt_one] with i hi hj
  rw [Real.dist_eq, abs_lt] at hi hj ⊢
  constructor
  · rw [← mul_lt_mul_iff_left₀ ht]
    linarith [le_dist_sq_flow (D i) (x i) (y i) ht.le,
      dist_sq_flow_le E a b ht.le, mul_pos hε ht]
  · rw [← mul_lt_mul_iff_left₀ ht]
    linarith [dist_sq_flow_le (D i) (x i) (y i) ht.le,
      le_dist_sq_flow E a b ht.le, mul_pos hε ht]

lemma tendsto_rayPair_of_ray
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, Cat (X i)]
    {D : ∀ i, Tits (X i)} {x : ∀ i, X i}
    {Y : Type*} [Cat Y] {E : Tits Y} {a : Y}
    (hv : Tendsto (fun i => size (D i 1)) l (𝓝 (size (E 1))))
    (hd : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun i => dist (D i t) (x i)) l (𝓝 (dist (E t) a))) :
    Tendsto (fun i => rayPair (D i) (x i)) l (𝓝 (rayPair E a)) := by
  simpa using tendsto_sub_of_flow (x := fun _ => 0) (a := 0) (y := x) (b := a)
    hv (by simpa)

lemma rayPair_cone {X : Type*} [Cone X] (D : Tits X) (x : X) :
    rayPair D x = pair (D 1) x := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pair_apply ..) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [D.as_dil t, pair_dil_left ht.le, mul_div_cancel_left₀ _ ht.ne']

@[simp] lemma rayPair_rad {X : Type*} [Cone X] (x y : X) :
    rayPair (rad x) y = pair x y := by rw [rayPair_cone, rad_one]

section
variable {X : Type*} [Axial X] (D : Tits X)

lemma Tits.len_apply {t : ℝ} (ht : 0 ≤ t) : len (D t) = t * len (D 1) := by
  rcases le_total t 1 with h | h
  · rw [← D.chord_fraction ht h, len_chord, fraction_eq ht h, len_zero, div_one]
    ring
  · rw [← D.chord_fraction zero_le_one h, len_chord, len_zero, mul_zero, zero_add, ← mul_assoc,
      mul_comm t, fraction_mul zero_le_one h, one_mul]

lemma len_flow (x : X) {s : ℝ} (hs : 0 ≤ s) :
    len (flow D x s) = len x + s * len (D 1) := by
  have h := (((tendsto_fraction s).const_sub 1).mul_const (len x)).add_const (s * len (D 1))
  rw [sub_zero, one_mul] at h
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_flow D x s).len h
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [len_chord, D.len_apply (hs.trans ht), ← mul_assoc _ t, fraction_mul hs ht]

lemma rayPair_shift (x : X) (s : ℝ) :
    rayPair D (shift x s) = rayPair D x + s * len (D 1) := by
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_pair_apply ..)
    ((tendsto_pair_apply ..).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [pair_shift_right, D.len_apply ht.le, add_div, mul_left_comm s,
    mul_div_cancel_left₀ _ ht.ne']

end

end OAI.NumberTheory.HeckeWeil.AR
