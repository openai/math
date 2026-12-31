module

public import OAI.Geometry.PlaneColoring.ClosedCircularArc
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Basic polar geometry

Lemmas for `ray`; angles use units of 60 degrees. Facts about equality,
distance, periodicity, topology and calculus.
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped Real ComplexConjugate RealInnerProductSpace

namespace OAI.Geometry.PlaneColoring

variable {s t : ℝ}

@[simp] lemma ray_zero : ray 0 = 1 := by simp [ray]

lemma ray_ne_zero (t : ℝ) : ray t ≠ 0 :=
  Complex.exp_ne_zero _

lemma ray_add (s t : ℝ) : ray (s + t) = ray s * ray t := by
  simp only [ray, add_mul, Complex.ofReal_add, Complex.exp_add]

lemma ray_neg (t : ℝ) : ray (-t) = conj (ray t) := by
  rw [ray, ray, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, neg_mul, Complex.ofReal_neg, Complex.conj_I, mul_neg]

lemma ray_sub (s t : ℝ) : ray (s - t) = ray s * conj (ray t) := by
  rw [sub_eq_add_neg, ray_add, ray_neg]

lemma ray_three_halves : ray (3 / 2) = Complex.I := by
  rw [ray, show 3 / 2 * (π / 3) = π / 2 by ring, Complex.exp_ofReal_mul_I]
  simp

lemma ray_add_three_halves (t : ℝ) : ray (t + 3 / 2) = ray t * Complex.I := by
  rw [ray_add, ray_three_halves]

@[simp] lemma ray_three : ray 3 = -1 := by
  rw [show (3:ℝ) = 3 / 2 + 3 / 2 by norm_num, ray_add_three_halves, ray_three_halves,
    Complex.I_mul_I]

@[simp] lemma ray_add_three (t : ℝ) : ray (t + 3) = -ray t := by simp [ray_add]

@[simp] lemma ray_sub_three (t : ℝ) : ray (t - 3) = -ray t := by simp [ray_sub]

local instance : Fact ((0:ℝ) < 6) := ⟨by norm_num⟩

private noncomputable def e : AddCircle (6:ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle (by norm_num)

lemma ray_eq_toCircle (t : ℝ) :
    ray t = (AddCircle.toCircle (t : AddCircle (6:ℝ)) : ℂ) := by
  rw [AddCircle.toCircle_apply_mk, ray,
    show 2 * π / 6 * t = t * (π / 3) by ring]
  rfl

private lemma ray_eq_e (t : ℝ) : ray t = (e t : ℂ) := by
  rw [ray_eq_toCircle, e, AddCircle.homeomorphCircle_apply]

lemma ray_eq_ray_iff_coe :
    ray s = ray t ↔ (s : AddCircle (6:ℝ)) = (t : AddCircle (6:ℝ)) := by
  rw [ray_eq_e, ray_eq_e]
  exact Subtype.coe_inj.trans e.injective.eq_iff

lemma ray_eq_ray_iff : ray s = ray t ↔ ∃ n : ℤ, s = t + n * (6:ℝ) := by
  rw [ray_eq_ray_iff_coe, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  apply exists_congr
  intro n
  rw [zsmul_eq_mul]
  constructor <;> intro h <;> linarith

lemma ray_periodic : Function.Periodic ray 6 := fun t =>
  ray_eq_ray_iff_coe.mpr (AddCircle.coe_add_period _ t)

@[simp] lemma ray_add_six (t : ℝ) : ray (t + 6) = ray t := ray_periodic t
@[simp] lemma ray_sub_six (t : ℝ) : ray (t - 6) = ray t := ray_periodic.sub_eq t

lemma ray_add_int_mul (t : ℝ) (n : ℤ) : ray (t + n * (6:ℝ)) = ray t :=
  ray_eq_ray_iff.mpr ⟨n, rfl⟩

lemma ray_injOn_Ico (t : ℝ) : InjOn ray (Ico t (t + 6)) :=
  fun _ ha _ hb h => (AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).mp (ray_eq_ray_iff_coe.mp h)

lemma ray_inj (h : |s - t| < 6) (h' : ray s = ray t) : s = t := by
  rcases le_total s t with hst | hts
  · exact ray_injOn_Ico s ⟨le_rfl, by linarith⟩ ⟨hst, by linarith [(abs_lt.mp h).1]⟩ h'
  · exact ray_injOn_Ico t ⟨hts, by linarith [(abs_lt.mp h).2]⟩ ⟨le_rfl, by linarith⟩ h'

theorem eventually_ray_ne (t : ℝ) (z : ℂ) : ∀ᶠ s in 𝓝[≠] t, ray s ≠ z := by
  by_cases h : ray t = z
  · subst z
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0:ℝ) < 6)] with s hs hne he
    exact hne (ray_inj (by simpa [Metric.mem_ball, Real.dist_eq] using hs) he)
  · exact (continuous_ray.continuousAt.eventually (eventually_ne_nhds h)).filter_mono
      nhdsWithin_le_nhds

lemma exists_ray_eq_Ico (a : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t ∈ Ico a (a + 6), ray t = z := by
  let c : Circle := ⟨z, by change dist z 0 = 1; simpa using hz⟩
  obtain ⟨p, hp⟩ := e.surjective c
  have hp' : p ∈ ((↑) : ℝ → AddCircle (6:ℝ)) '' Ico a (a + 6) := by
    rw [AddCircle.coe_image_Ico_eq]
    exact mem_univ _
  obtain ⟨t, ht, rfl⟩ := hp'
  refine ⟨t, ht, ?_⟩
  rw [ray_eq_e, hp]

lemma exists_ray_eq {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, ray t = z := by
  obtain ⟨t, -, h⟩ := exists_ray_eq_Ico 0 hz
  exact ⟨t, h⟩

lemma exists_add_ray_eq {x y : ℂ} (h : dist x y = 1) : ∃ t, x + ray t = y := by
  rw [dist_comm, dist_eq_norm] at h
  obtain ⟨t, ht⟩ := exists_ray_eq h
  exact ⟨t, by rw [ht, add_sub_cancel]⟩

@[simp] lemma dist_add_ray (x : ℂ) (t : ℝ) : dist x (x + ray t) = 1 := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_ray]

@[simp] lemma dist_add_ray' (x : ℂ) (t : ℝ) : dist (x + ray t) x = 1 := by
  rw [dist_comm, dist_add_ray]

lemma map_ray_nhds (t : ℝ) : map ray (𝓝 t) = 𝓝[{z : ℂ | ‖z‖ = 1}] (ray t) := by
  have hm : map ((↑) : ℝ → AddCircle (6:ℝ)) (𝓝 t) = 𝓝 (t : AddCircle (6:ℝ)) :=
    (QuotientAddGroup.nhds_eq _ _).symm
  rw [ray_eq_e t, show ray = (fun c : Circle => (c : ℂ)) ∘ e ∘ ((↑) : ℝ → AddCircle (6:ℝ)) by
    funext t; exact ray_eq_e t]
  rw [← map_map, ← map_map, hm, Homeomorph.map_nhds_eq]
  rw [show {z : ℂ | ‖z‖ = 1} = Metric.sphere 0 1 by ext; simp]
  exact map_nhds_subtype_val (s := Metric.sphere (0 : ℂ) 1) (e t)

lemma hasDerivAt_ray (t : ℝ) :
    HasDerivAt ray ((π / 3) • ray (t + 3 / 2)) t := by
  rw [ray_add_three_halves, Complex.real_smul, mul_left_comm]
  apply HasDerivAt.cexp
  apply HasDerivAt.mul_const
  apply HasDerivAt.ofReal_comp
  simpa using (hasDerivAt_id' t).mul_const (π / 3)

lemma inner_ray (s t : ℝ) :
    ⟪ray s, ray t⟫ = Real.cos ((s - t) * (π / 3)) := by
  rw [real_inner_comm, Complex.inner, ← ray_sub, ray, Complex.exp_ofReal_mul_I]
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_self, add_zero]

lemma inner_ray_abs (s t : ℝ) :
    ⟪ray s, ray t⟫ = Real.cos (|s - t| * (π / 3)) := by
  rw [inner_ray, ← Real.cos_abs, abs_mul, abs_of_pos (show 0 < π / 3 by positivity)]

private lemma angle_mem (h : |s - t| ≤ 3) : |s - t| * (π / 3) ∈ Icc 0 π := by
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 3 * (π / 3) := by gcongr
    _ = π := by ring

lemma inner_ray_lt_iff {u v : ℝ} (h : |s - t| ≤ 3) (h' : |u - v| ≤ 3) :
    ⟪ray s, ray t⟫ < ⟪ray u, ray v⟫ ↔ |u - v| < |s - t| := by
  rw [inner_ray_abs, inner_ray_abs, Real.strictAntiOn_cos.lt_iff_gt (angle_mem h) (angle_mem h')]
  exact mul_lt_mul_iff_of_pos_right (by positivity)

lemma dist_ray_sq (s t : ℝ) : dist (ray s) (ray t) ^ 2 = 2 - 2 * ⟪ray s, ray t⟫ := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_ray, norm_ray]
  ring

lemma dist_ray_lt_iff {u v : ℝ} (h : |s - t| ≤ 3) (h' : |u - v| ≤ 3) :
    dist (ray s) (ray t) < dist (ray u) (ray v) ↔ |s - t| < |u - v| := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, dist_ray_sq, dist_ray_sq,
    sub_lt_sub_iff_left, mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), inner_ray_lt_iff h' h]

lemma dist_ray_add_one (s : ℝ) : dist (ray s) (ray (s + 1)) = 1 := by
  rw [dist_comm]
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [dist_ray_sq, inner_ray, add_sub_cancel_left, one_mul, Real.cos_pi_div_three]
  norm_num

lemma dist_ray_lt_one (h : |s - t| ≤ 3) :
    dist (ray s) (ray t) < 1 ↔ |s - t| < 1 := by
  convert dist_ray_lt_iff h (s := s) (u := 0) (v := 0+1) (by norm_num) using 1
  · rw [dist_ray_add_one]
  · norm_num

lemma one_lt_dist_ray (h : |s - t| ≤ 3) :
    1 < dist (ray s) (ray t) ↔ 1 < |s - t| := by
  convert dist_ray_lt_iff (s := 0) (t := 0+1) (by norm_num) h using 1
  · rw [dist_ray_add_one]
  · norm_num

lemma dist_ray_eq_one (h : |s - t| ≤ 3) :
    dist (ray s) (ray t) = 1 ↔ |s - t| = 1 := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt (a := dist ..), dist_ray_lt_one h, one_lt_dist_ray h,
    not_lt, not_lt, ← le_antisymm_iff]

lemma inner_ray_quarter (s : ℝ) : ⟪ray (s + 3 / 2), ray s⟫ = 0 := by
  rw [inner_ray, add_sub_cancel_left, show 3 / 2 * (π / 3) = π / 2 by ring, Real.cos_pi_div_two]

lemma inner_ray_pos (h : |s - t| ≤ 3) :
    0 < ⟪ray s, ray t⟫ ↔ |s - t| < 3 / 2 := by
  convert inner_ray_lt_iff (s := 0 + 3 / 2) (t := 0) (by norm_num) h using 1
  · rw [inner_ray_quarter]
  · norm_num

lemma inner_ray_neg (h : |s - t| ≤ 3) :
    ⟪ray s, ray t⟫ < 0 ↔ 3 / 2 < |s - t| := by
  convert inner_ray_lt_iff (u := 0 + 3 / 2) (v := 0) h (by norm_num) using 1
  · rw [inner_ray_quarter]
  · norm_num

end OAI.Geometry.PlaneColoring
