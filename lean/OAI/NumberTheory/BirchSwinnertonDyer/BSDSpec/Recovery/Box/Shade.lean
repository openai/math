module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Observation
public import Mathlib.Analysis.Complex.Liouville

/-!
# A scalar tapering estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set
open Complex (I)

/-- Cut off at height and left edges, transitioning from half-height and −θ minus half-depth. -/
def shade (b d θ : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 (min (2 + (2/d) * (θ + z.re)) (2 - (2/b) * |z.im|)))

/-- Also use this projection horizontally, e.g. to continue tests constantly
to the right. Both sides clipped for numerical range of exponents. -/
def land (d a : ℝ) (z : ℂ) : ℂ :=
  ⟨min a (max (-d) z.re), z.im⟩

theorem shade_mem (b d θ : ℝ) (z : ℂ) : shade b d θ z ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem land_re (d a : ℝ) (z : ℂ) : (land d a z).re ≤ a := min_le_left ..

variable {b d θ a w C : ℝ}

theorem live (hb : 0 < b) (hd : 0 < d)
    {z : ℂ} (hz : shade b d θ z ≠ 0) : -(θ+d) ≤ z.re ∧ |z.im| ≤ b := by
  have hp : 0 < shade b d θ z := (shade_mem ..).1.lt_of_ne hz.symm
  simp only [shade, lt_sup_iff, lt_self_iff_false, false_or, lt_inf_iff] at hp
  constructor
  · have h := hp.2.1
    field_simp at h
    linarith
  · have h := hp.2.2
    field_simp at h
    linarith

theorem land_eq (hb : 0 < b) (hd : 0 < d)
    {z : ℂ} (hz : shade b d θ z ≠ 0) (ha : z.re ≤ a) : land (θ+d) a z = z := by
  rw [land, max_eq_right (live hb hd hz).1, min_eq_right ha]

theorem shade_one (hb : 0 < b) (hd : 0 < d)
    {z : ℂ} (hz : ‖z‖ ≤ b/2) (hx : -(d/2) ≤ θ + z.re) : shade b d θ z = 1 := by
  refine (shade_mem ..).2.antisymm (le_max_of_le_right
    (le_min le_rfl (le_min ?_ ?_)))
  · field_simp
    linarith
  · field_simp
    linarith [Complex.abs_im_le_norm z]

theorem land_sub (d a : ℝ) (x y : ℂ) :
    ‖land d a x - land d a y‖ ≤ 2 * ‖x-y‖ := by
  rw [two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (Complex.abs_im_le_norm (x-y)))
  refine (abs_min_sub_min_le_max ..).trans (max_le (by simp) ?_)
  exact (abs_max_sub_max_le_max ..).trans (max_le (by simp) (Complex.abs_re_le_norm (x-y)))

theorem shade_sub (hb : 1 ≤ b) (hd : 0 < d) (hw : 1 ≤ w) (hdw : 1 ≤ w*d)
    (x y : ℂ) : |shade b d θ x - shade b d θ y| ≤ 2*w * ‖x-y‖ := by
  have bp : 0 < b := by linarith
  have wp : 0 < w := by linarith
  have hp : 0 ≤ 2*w * ‖x-y‖ := by positivity
  refine (abs_max_sub_max_le_max ..).trans (max_le (by simpa using hp)
    ((abs_min_sub_min_le_max ..).trans (max_le (by simpa using hp)
      ((abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)))))
  · rw [add_sub_add_left_eq_sub, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos (by positivity : 0 < 2/d)]
    exact mul_le_mul ((div_le_iff₀ hd).mpr (by linarith)) (Complex.abs_re_le_norm (x-y))
      (abs_nonneg _) (by positivity)
  · rw [sub_sub_sub_cancel_left, abs_sub_comm, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 2/b)]
    exact mul_le_mul ((div_le_iff₀ bp).mpr (by nlinarith))
      ((abs_abs_sub_abs_le_abs_sub ..).trans (Complex.abs_im_le_norm (x-y)))
      (abs_nonneg _) (by positivity)

/-- From an analytic size estimate to a test bound. -/
theorem shade_test (hb : 1 ≤ b) (hd : 0 < d) (hw : 1 ≤ w) (hdw : 1 ≤ w*d)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (bound : ∀ z, z.re ≤ a + 1/w → ‖F z‖ ≤ C)
    {K : ℝ} (hK : 4*w*C ≤ K)
    (Y : ℝ) :
    Test (box Y b (θ+d)) K
      (fun z => let x := z-I*Y; ((shade b d θ x : ℂ) * F (land (θ+d) a x)).re) := by
  have bp : 0 < b := by linarith
  have wp : 0 < w := by linarith
  have r : 0 < 1/w := by positivity
  have der (z : ℂ) (hz : z.re ≤ a) : ‖deriv F z‖ ≤ C*w := by
    rw [← div_inv_eq_mul, ← one_div]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le r hF.diffContOnCl
      (fun u hu => bound _ ?_)
    have h := Complex.re_le_norm (u-z)
    rw [Complex.sub_re] at h
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    linarith
  have cv : Convex ℝ {z : ℂ | z.re ≤ a} :=
    convex_halfSpace_le Complex.reLm.isLinear a
  let f x := F (land (θ+d) a x)
  let g (x : ℂ) := (shade b d θ x : ℂ)
  have small (x) : ‖f x‖ ≤ C := bound _ ((land_re ..).trans (by linarith))
  have faint (x) : ‖g x‖ ≤ 1 := by
    simpa [g, abs_of_nonneg (shade_mem b d θ x).1] using (shade_mem b d θ x).2
  have cp : 0 ≤ C := (norm_nonneg _).trans (small 0)
  constructor
  · intro z hz
    have : shade b d θ (z-I*Y) = 0 := by
      by_contra h
      exact hz (by simpa [box] using live bp hd h)
    simp [this]
  · intro z
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    refine (mul_le_mul (faint _) (small _) (norm_nonneg _) zero_le_one).trans ?_
    nlinarith
  intro z u
  let x := z-I*Y
  let y := u-I*Y
  rw [dist_eq_norm, show z-u = x-y by simp [x,y]]
  change |(g x * f x).re - (g y * f y).re| ≤ _
  rw [← Complex.sub_re, show g x * f x - g y * f y =
    g x * (f x - f y) + (g x - g y)*f y by ring]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans ?_)
  rw [norm_mul, norm_mul]
  have df : ‖f x - f y‖ ≤ C*w * (2*‖x-y‖) :=
    (cv.norm_image_sub_le_of_norm_deriv_le (fun z _ => hF z) der
      (land_re ..) (land_re ..)).trans
        (mul_le_mul_of_nonneg_left (land_sub ..) (by positivity))
  have dg : ‖g x - g y‖ ≤ 2*w * ‖x-y‖ := by
    simpa only [g, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      using shade_sub (θ := θ) hb hd hw hdw x y
  grw [faint, df, dg, small]
  calc
    _ = 4*w*C * ‖x-y‖ := by ring
    _ ≤ _ := by gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
