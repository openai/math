module

public import OAI.Geometry.PlaneColoring.Cover.BeamHull
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Two unit circles
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

theorem sum_lt_two (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ‖x + y‖ < 2 := by
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, hx, hy] at h
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), norm_add_sq_real, hx, hy]
  linarith

theorem two_intersections (hne : x ≠ y) (hlt : dist x y < 2) :
    ∃ l r : ℝ, l < r ∧ r < l + 6 ∧
      (dist x y < 1 → l+2 < r ∧ r < l+4) ∧
      ∀ s, dist (x + ray s) y = 1 ↔ ray s = ray l ∨ ray s = ray r := by
  obtain ⟨c, hc⟩ := exists_ray_eq
    (NormedSpace.norm_normalize_eq_one_iff.mpr (sub_ne_zero.mpr hne.symm))
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hne
  have he : y-x = d • ray c := by
    rw [hc, show d = ‖y-x‖ by rw [← dist_eq_norm, dist_comm],
      NormedSpace.norm_smul_normalize]
  let f := fun s => ⟪ray s, ray c⟫_ℝ
  have hf : Continuous f := continuous_ray.inner continuous_const
  have hd_iff (s) : dist (x + ray s) y = 1 ↔ f s = d/2 := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_eq_norm,
      show x + ray s - y = ray s - (y-x) by abel, norm_sub_sq_real, norm_ray,
      show ‖y-x‖ = d by rw [← dist_eq_norm, dist_comm],
      he, real_inner_smul_right]
    change 1^2 - 2 * (d * f s) + d^2 = 1^2 ↔ _
    rw [← mul_right_inj' hd.ne' (b := f s)]
    constructor <;> intro h <;> linarith
  have hi : d/2 ∈ Ioo (f (c + 3/2)) (f c) := by
    dsimp only [f]
    rw [inner_ray_quarter, real_inner_self_eq_norm_sq, norm_ray]
    change d < 2 at hlt
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r, ⟨hr, hr'⟩, er⟩ := intermediate_value_Ioo' (by linarith) hf.continuousOn hi
  have hdr : |r - c| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨c+c-r, r, by linarith, by linarith, ?_, fun s => ?_⟩
  · intro (hd1 : d < 1)
    have h1 : f r < f (c+1) := by
      rw [er]
      dsimp only [f]
      rw [inner_ray, add_sub_cancel_left, one_mul, Real.cos_pi_div_three]
      linarith
    have h2 := (inner_ray_lt_iff hdr (by rw [add_sub_cancel_left]; norm_num)).mp h1
    rw [add_sub_cancel_left, abs_one, abs_of_pos (sub_pos.mpr hr)] at h2
    constructor <;> linarith
  · rw [hd_iff, ← er]
    dsimp only [f]
    constructor
    · obtain ⟨t,ht,et⟩ := close_angle c s
      rw [← et]
      intro h
      have heq : |t-c| = |r-c| :=
        le_antisymm (not_lt.mp (by rw [← inner_ray_lt_iff ht hdr, h]; exact lt_irrefl _))
          (not_lt.mp (by rw [← inner_ray_lt_iff hdr ht, h]; exact lt_irrefl _))
      rcases abs_eq_abs.mp heq with e|e
      · right; congr 1; linarith
      · left; congr 1; linarith
    · rintro (e|e)
      · rw [e, inner_ray_abs, inner_ray_abs, show c+c-r-c = -(r-c) by ring, abs_neg]
      · rw [e]

end OAI.Geometry.PlaneColoring.Cover
