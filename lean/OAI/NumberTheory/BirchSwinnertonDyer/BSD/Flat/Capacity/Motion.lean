module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Hilbert
public import OAI.NumberTheory.BirchSwinnertonDyer.Bus
public import Mathlib.Analysis.Calculus.Rademacher

/-! Blowing up around a regular point and measuring motion at first order. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
open BSD.H

variable {P Q K L M : Type}

open Set _root_.Filter Filter Topology
open scoped RealInnerProductSpace Classical
variable {n : ℕ}

open CAT MeasureTheory
variable [MetricSpace P]

structure Motion (P : Type) [MetricSpace P] (n : ℕ) where
  f : E n → P
  iso : Isometry f
  y : P
  v : D n
  vnorm : ‖v‖ = dist (f 0) y
  slope (z : E n) : Tendsto (fun h : ℝ => (dist (f (h • z)) y^2 - dist (f 0) y^2) / h)
    (𝓝[>] 0) (𝓝 (-2*⟪embed n z,v⟫))

namespace Motion

lemma extend_unit (a : E n) (ha : ‖a‖ ≤ 1) :
    ∃ v : D n, ‖v‖ = 1 ∧ ∀ z, ⟪embed n z,v⟫ = ⟪z,a⟫ := by
  let b : D n := EuclideanSpace.single none (Real.sqrt (1-‖a‖^2))
  have hb (z) : ⟪embed n z,b⟫ = 0 := by simp [b, EuclideanSpace.inner_single_right]
  refine ⟨embed n a + b, ?_, fun z => by simp [inner_add_right, hb]⟩
  have h : 0 ≤ 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_add_sq_real, hb]
  simp [b, h]

lemma ae_motion {w : E n → P} (hw : Isometry w) (y : P) :
    ∀ᵐ p : E n, ∃ m : Motion P n, m.f = (fun z => w (p+z)) ∧ m.y = y := by
  have h : LipschitzWith 1 (fun p => dist (w p) y) := by
    simpa [Function.comp_def] using (LipschitzWith.dist_left y).comp hw.lipschitzWith
  filter_upwards [h.ae_differentiableAt] with p hp
  obtain ⟨L,hL⟩ := hp
  obtain ⟨a,ha,ha'⟩ := extend_unit ((InnerProductSpace.toDual ℝ _).symm L)
    (by simpa using hL.le_of_lipschitz h)
  refine ⟨⟨_, hw.comp (isometry_add_left p), y, (-dist (w p) y) • a, ?_, ?_⟩, rfl, rfl⟩
  · simp [norm_smul,ha]
  intro z
  have hg := (HasDerivAt.tendsto_slope_zero
    (HasDerivAt.pow (hL.hasLineDerivAt z) 2)).mono_left (nhdsGT_le_nhdsNE 0)
  rw [real_inner_smul_right, ha', real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simpa [← mul_assoc, div_eq_inv_mul] using hg

variable (m : Motion P n)

/-- The Euclidean model. -/
def pose (z : E n) (s : ℝ) : D n := embed n z + s • m.v

lemma pose_sq (z w : E n) (s t : ℝ) :
    dist (m.pose z s) (m.pose w t)^2 =
      dist z w^2 + 2*(s-t)*(⟪embed n z,m.v⟫ - ⟪embed n w,m.v⟫) +
      (s-t)^2 * dist (m.f 0) m.y^2 := by
  have he : m.pose z s - m.pose w t = (embed n z - embed n w) + (s-t) • m.v := by
    rw [pose, pose, sub_smul]
    abel
  rw [dist_eq_norm, he, norm_add_sq_real, ← dist_eq_norm, LinearIsometry.dist_map,
    real_inner_smul_right, inner_sub_left, norm_smul, m.vnorm, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

def base (h : ℝ) (z : E n) := m.f (h • z)

lemma dist_base {h : ℝ} (hh : 0 < h) (z w) :
    dist (m.base h z) (m.base h w) = h * dist z w := by
  rw [base, base, m.iso.dist_eq, dist_smul₀, Real.norm_of_nonneg hh.le]

lemma len_lim (z) :
    Tendsto (fun h => dist (m.base h z) m.y) (𝓝[>] 0) (𝓝 (dist (m.f 0) m.y)) := by
  have h := (show Continuous (fun h => dist (m.base h z) m.y) from
    (m.iso.continuous.comp (continuous_id.smul continuous_const)).dist continuous_const).tendsto 0
  simpa [base] using h.mono_left (nhdsWithin_le_nhds (s := Ioi _))

lemma diff_lim (z w) :
    Tendsto (fun h => (dist (m.base h z) m.y^2 - dist (m.base h w) m.y^2) / h)
      (𝓝[>] 0) (𝓝 (-2*(⟪embed n z,m.v⟫ - ⟪embed n w,m.v⟫))) := by
  simpa [base, ← sub_div, mul_sub] using (m.slope z).sub (m.slope w)

lemma tend_zero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma small_pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin

lemma small_time {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ h in 𝓝[>] 0, s*h ∈ Icc 0 1 := by
  filter_upwards [small_pos, (tend_zero.const_mul s).eventually_le_const (by simp : s*0 < 1)]
    with h hh hle
  exact ⟨mul_nonneg hs hh.le, hle⟩

def upper (h : ℝ) (z w) (s : ℝ) :=
  (1-s*h)*dist z w^2 + s*((dist (m.base h w) m.y^2 - dist (m.base h z) m.y^2)/h) +
    s^2 * dist (m.base h z) m.y^2

lemma upper_lim (z w) (s : ℝ) :
    Tendsto (fun h => m.upper h z w s) (𝓝[>] 0)
      (𝓝 (dist (m.pose z s) (m.pose w 0)^2)) := by
  rw [pose_sq]
  convert! ((((tend_zero.const_mul s).const_sub 1).mul_const (dist z w^2)).add
    ((m.diff_lim w z).const_mul s)).add (((m.len_lim z).pow 2).const_mul (s^2)) using 2
  ring

variable [CAT0 P]

def send (h : ℝ) (z : E n) (s : ℝ) : P := mix (s*h) (m.base h z) m.y

lemma upper_bound (z w) {s h : ℝ} (hh : 0 < h) (hs : s*h ∈ Icc 0 1) :
    (dist (m.send h z s) (m.base h w) / h)^2 ≤ m.upper h z w s := by
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hh), dist_comm]
  refine (dist_mix_sq_le hs _ _ _).trans (le_of_eq ?_)
  rw [dist_comm (m.base h w) (m.base h z), dist_base _ hh, upper]
  field_simp
  ring

lemma map_mix {X : Type} [MetricSpace X] [CAT0 X] {f : X → P} (hf : Isometry f)
    {s : ℝ} (hs : s ∈ Icc 0 1) (x y : X) :
    mix s (f x) (f y) = f (mix s x y) := by
  refine (IsMix.eq_mix ?_ hs).symm
  simpa [IsMix, hf.dist_eq] using isMix_mix hs x y

omit [CAT0 P] in
lemma pose_dist (z w) (s : ℝ) : dist (m.pose z s) (m.pose w s) = dist z w := by
  simp [pose]

lemma one_sided (z w) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun h => (dist (m.send h z s) (m.base h w) / h)^2)
      (𝓝[>] 0) (𝓝 (dist (m.pose z s) (m.pose w 0)^2)) := by
  let W := z + z - w
  have hpm : mix (1/2) (m.pose w 0) (m.pose W 0) = m.pose z 0 := by
    rw [mix_eq_smul in_half]
    simp [pose,W]
    module
  have hbm (h) : mix (1/2) (m.base h w) (m.base h W) = m.base h z := by
    rw [base, base, base, map_mix m.iso in_half, mix_eq_smul in_half]
    congr 1
    dsimp [W]
    module
  have hpose := dist_mix_sq_eq in_half (m.pose z s) (m.pose w 0) (m.pose W 0)
  rw [hpm, pose_sq, dist_self, m.pose_dist w W] at hpose
  have low := ((((m.len_lim z).pow 2).const_mul (2*s^2)).add_const
    (dist w W^2 / 2)).sub (m.upper_lim z W s)
  have e : 2*s^2*dist (m.f 0) m.y^2 + dist w W^2/2 -
      dist (m.pose z s) (m.pose W 0)^2 = dist (m.pose z s) (m.pose w 0)^2 := by
    linarith only [hpose]
  rw [e] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low (m.upper_lim z w s) ?_ ?_
  · filter_upwards [small_pos, small_time hs] with h hh hs'
    refine (sub_le_sub_left (m.upper_bound z W hh hs') _).trans ?_
    have hcat := dist_mix_sq_le in_half (m.send h z s) (m.base h w) (m.base h W)
    have he : dist (m.send h z s) (m.base h z) = s*h*dist (m.base h z) m.y :=
      (dist_comm ..).trans (dist_mix_left hs' ..)
    rw [hbm, he, m.dist_base hh] at hcat
    field_simp
    linarith only [hcat]
  · filter_upwards [small_pos, small_time hs] with h hh hs'
    exact m.upper_bound z w hh hs'

lemma send_sq (z w) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun h => (dist (m.send h z s) (m.send h w t) / h)^2)
      (𝓝[>] 0) (𝓝 (dist (m.pose z s) (m.pose w t)^2)) := by
  have low := (((m.one_sided z w hs).add (m.one_sided w z ht)).sub_const (dist z w^2)).sub
    (((m.len_lim z).mul (m.len_lim w)).const_mul (2*s*t))
  have e : dist (m.pose z s) (m.pose w 0)^2 + dist (m.pose w t) (m.pose z 0)^2 -
      dist z w^2 - 2*s*t*(dist (m.f 0) m.y * dist (m.f 0) m.y) =
      dist (m.pose z s) (m.pose w t)^2 := by
    rw [pose_sq, pose_sq, pose_sq, dist_comm w z]
    ring
  rw [e] at low
  have up := (((((tend_zero.const_mul t).const_sub 1).mul (m.one_sided z w hs)).add
    ((m.diff_lim z w).const_mul t)).add
    ((((tend_zero.const_mul (s^2)).const_add (-2*s)).const_mul t).mul ((m.len_lim z).pow 2))).add
    (((m.len_lim w).pow 2).const_mul (t^2))
  have e : (1-t*0)*dist (m.pose z s) (m.pose w 0)^2 +
      t*(-2*(⟪embed n z,m.v⟫ - ⟪embed n w,m.v⟫)) +
      t*(-2*s + s^2*0)*dist (m.f 0) m.y^2 + t^2*dist (m.f 0) m.y^2 =
      dist (m.pose z s) (m.pose w t)^2 := by
    rw [pose_sq, pose_sq]
    ring
  rw [e] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
  · filter_upwards [small_pos, small_time hs, small_time ht] with h hh hs' ht'
    have hq := quad (m.send h z s) (m.base h z) (m.base h w) (m.send h w t)
    have h1 : dist (m.send h z s) (m.base h z) = s*h*dist (m.base h z) m.y :=
      (dist_comm ..).trans (dist_mix_left hs' ..)
    have h2 : dist (m.base h w) (m.send h w t) = t*h*dist (m.base h w) m.y :=
      dist_mix_left ht' ..
    rw [m.dist_base hh, h1, h2, dist_comm (m.base h z)] at hq
    field_simp
    linear_combination hq
  · filter_upwards [small_pos, small_time hs, small_time ht] with h hh hs' ht'
    have hcat : dist (m.send h z s) (m.send h w t)^2 ≤ _ :=
      dist_mix_sq_le ht' (m.send h z s) (m.base h w) m.y
    have h1 : dist (m.send h z s) m.y = (1-s*h)*dist (m.base h z) m.y :=
      dist_mix_right hs' ..
    rw [h1] at hcat
    field_simp
    linear_combination hcat

lemma send_dist (z w) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun h => dist (m.send h z s) (m.send h w t) / h)
      (𝓝[>] 0) (𝓝 (dist (m.pose z s) (m.pose w t))) := by
  have h := (m.send_sq z w hs ht).sqrt
  rw [Real.sqrt_sq dist_nonneg] at h
  refine h.congr' ?_
  filter_upwards [small_pos] with a ha
  exact Real.sqrt_sq (by positivity)

lemma send_mix (w) {s a : ℝ} (hs : 0 ≤ s) (ha : a ∈ Icc 0 1) :
    Tendsto (fun h => dist (m.send h (a • w) s)
      (mix a (m.send h 0 s) (m.send h w s)) / h) (𝓝[>] 0) (𝓝 0) := by
  have u := (((m.send_sq (a • w) 0 hs hs).const_mul (1-a)).add
    ((m.send_sq (a • w) w hs hs).const_mul a)).sub
    ((m.send_sq 0 w hs hs).const_mul (a*(1-a)))
  rw [pose_dist, pose_dist, pose_dist, ← dist_mix_sq_eq ha, mix_eq_smul ha] at u
  simp only [smul_zero, zero_add, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at u
  have v := u.sqrt
  rw [Real.sqrt_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v ?_ ?_
  · filter_upwards [small_pos] with h hh
    positivity
  filter_upwards [small_pos] with h hh
  apply Real.le_sqrt_of_sq_le
  field_simp
  exact dist_mix_sq_le ha _ _ _

def chord (w : E n) (Y : P) (R h s : ℝ) :=
  mix (R*h) (m.send h 0 s) (mix (s*h) (m.f w) Y)

lemma chord_rough (w) (Y) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 0 ≤ R → ∀ᶠ h in 𝓝[>] 0,
      dist (m.send h (R • w) s) (m.chord w Y R h s) / h ≤ C := by
  refine ⟨s * ((dist (m.f 0) m.y + dist (m.f w) m.y) +
    (dist (m.f 0) m.y + dist (m.f w) Y)), by positivity, fun R hR => ?_⟩
  filter_upwards [small_pos, small_time hs, small_time hR] with h hh hs' hr
  apply (div_le_iff₀ hh).mpr
  have he : m.base h (R • w) = mix (R*h) (m.f 0) (m.f w) := by
    rw [map_mix m.iso hr, mix_eq_smul hr, smul_zero, zero_add, base, smul_smul, mul_comm h]
  have hc (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (1-R*h)*x + R*h*y ≤ x+y :=
    add_le_add (mul_le_of_le_one_left hx (in_flip hr).2) (mul_le_of_le_one_left hy hr.2)
  refine (dist_triangle _ (m.base h (R • w)) _).trans ?_
  rw [dist_comm, send, dist_mix_left hs', he, chord]
  have h1 : dist (mix (R*h) (m.f 0) (m.f w)) m.y ≤
      dist (m.f 0) m.y + dist (m.f w) m.y := by
    rw [dist_comm, dist_comm _ m.y, dist_comm (m.f w)]
    exact (dist_mix_le hr ..).trans (hc _ _ dist_nonneg dist_nonneg)
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 hs'.1)
    ((dist_mix_mix_le hr ..).trans (hc _ _ dist_nonneg dist_nonneg))).trans ?_
  rw [send, base, smul_zero, dist_mix_left hs', dist_mix_left hs']
  exact le_of_eq (by ring)

lemma chord_close (w) (Y) {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) :
    Tendsto (fun h => dist (m.send h (R • w) s) (m.chord w Y R h s) / h)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,-,hC⟩ := m.chord_rough w Y hs
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [small_pos] with h hh
    exact hb.trans_le (by positivity)
  have : ∀ᶠ a in 𝓝[>] (0:ℝ), a*C < b :=
    (tend_zero.mul_const C).eventually (gt_mem_nhds (by simpa))
  obtain ⟨a,ha,ha',ha''⟩ := (small_pos.and
    ((tend_zero.eventually_le_const zero_lt_one).and this)).exists
  have A : a ∈ Icc 0 1 := ⟨ha.le,ha'⟩
  let S := R / a
  have hS : 0 ≤ S := div_nonneg hR ha.le
  have hSR : a*S = R := mul_div_cancel₀ _ ha.ne'
  have v := (m.send_mix (S • w) hs A).eventually (gt_mem_nhds (sub_pos.mpr ha''))
  filter_upwards [v, small_pos, hC S hS, small_time hS] with h hv hh hc hs'
  have hmix : mix a (m.send h 0 s) (m.chord w Y S h s) = m.chord w Y R h s := by
    rw [chord, chord, mix_comp A hs', ← mul_assoc, hSR]
  have h1 := dist_mix_mix_le A (m.send h 0 s) (m.send h (S • w) s)
    (m.send h 0 s) (m.chord w Y S h s)
  rw [dist_self, mul_zero, zero_add, hmix] at h1
  change dist _ _ / h < b - a*C at hv
  rw [smul_smul, hSR, div_lt_iff₀ hh] at hv
  rw [div_le_iff₀ hh] at hc
  apply (div_lt_iff₀ hh).mpr
  refine (dist_triangle _ (mix a (m.send h 0 s) (m.send h (S • w) s)) _).trans_lt ?_
  linear_combination hv + h1 + a * hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity.Motion
