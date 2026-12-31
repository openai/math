module

public import OAI.Geometry.PlaneColoring.PolarInnerProduct

/-!
# Cap geometry

A cap on `S(x)` for a point y with 0 < dist x y ≤ 1 is the arc in the
closed unit disk about y. We represent it with a pair of endpoint angles.
The parameter `Cap.angle` runs from either endpoint towards the other.
-/

@[expose] public section
noncomputable section

open Set
open scoped Real RealInnerProductSpace ComplexConjugate

namespace OAI.Geometry.PlaneColoring.Cover.Ribbon

structure Cap (x y : ℂ) where
  a : ℝ
  b : ℝ
  lo : 2 ≤ b - a
  hi : b - a < 3
  step : y - x = ray a + ray b

namespace Cap

def scale (t : ℝ) : ℝ := 2 * Real.cos (t * (π / 3))

theorem ray_pair (s t : ℝ) : ray (s - t) + ray (s + t) = scale t • ray s := by
  rw [ray_sub, ray_add, ← mul_add, Complex.real_smul, mul_comm]
  congr 1
  rw [ray, Complex.exp_ofReal_mul_I, scale, Complex.ofReal_mul, Complex.ofReal_ofNat,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

variable {x y : ℂ} {s t : ℝ}

theorem exists_of_dist (hne : x ≠ y) (hd : dist x y ≤ 1) : Nonempty (Cap x y) := by
  have d := dist_pos.mpr hne
  obtain ⟨s, hs⟩ : ∃ s, y-x = dist x y • ray s := by
    obtain ⟨s, hs⟩ := exists_ray_eq (z := (dist x y)⁻¹ • (y-x)) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
        dist_comm y, inv_mul_cancel₀ d.ne'])
    exact ⟨s, by rw [hs, smul_inv_smul₀ d.ne']⟩
  have h₁ : scale 1 = 1 := by norm_num [scale]
  have h₂ : scale (3/2) = 0 := by
    rw [scale, show 3 / 2 * (π / 3) = π / 2 by ring]
    simp
  have hc : Continuous scale := by unfold scale; fun_prop
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := intermediate_value_Icc' (show (1:ℝ) ≤ 3/2 by norm_num)
    hc.continuousOn (show dist x y ∈ _ from ⟨h₂.le.trans d.le, hd.trans h₁.ge⟩)
  have : t < 3/2 := ht'.lt_of_ne (by rintro rfl; linarith)
  exact ⟨⟨s-t, s+t, by linarith, by linarith, by rw [ray_pair, he, ← hs]⟩⟩

variable (C : Cap x y)

def mid : ℝ := (C.a + C.b) / 2

theorem direction : ∃ r : ℝ, 0 < r ∧ y-x = r • ray C.mid := by
  let t := (C.b - C.a) / 2
  have hp : 0 < t := by unfold t; linarith [C.lo]
  have hlt : t < 3/2 := by unfold t; linarith [C.hi]
  have hc : 0 < Real.cos (t * (π / 3)) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, show 0 < t * (π / 3) by positivity], ?_⟩
    simpa only [show 3/2 * (π / 3) = π / 2 by ring] using
      mul_lt_mul_of_pos_right hlt (show 0 < π / 3 by positivity)
  refine ⟨scale t, by unfold scale; positivity, ?_⟩
  rw [← ray_pair, show C.mid - t = C.a by unfold mid t; ring,
    show C.mid + t = C.b by unfold mid t; ring]
  exact C.step

theorem dist_left : dist (x + ray C.a) y = 1 := by
  rw [dist_comm, dist_eq_norm, ← sub_sub, C.step, add_sub_cancel_left, norm_ray]

theorem dist_mono (hs : |s - C.mid| ≤ 3) (ht : |t - C.mid| ≤ 3) :
    dist (x + ray s) y < dist (x + ray t) y ↔ |s - C.mid| < |t - C.mid| := by
  obtain ⟨r, hr, h⟩ := C.direction
  have sq (z : ℝ) :
      dist (x + ray z) y ^ 2 = 1 - 2 * (r * ⟪ray z, ray C.mid⟫) + ‖y-x‖ ^ 2 := by
    rw [dist_eq_norm, show x + ray z - y = ray z - (y - x) by abel, norm_sub_sq_real,
      h, norm_ray, one_pow, real_inner_smul_right]
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, sq, sq, add_lt_add_iff_right, sub_lt_sub_iff_left,
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), mul_lt_mul_iff_right₀ hr, inner_ray_lt_iff ht hs]

theorem mid_diff : |C.a - C.mid| = (C.b - C.a) / 2 := by
  unfold mid
  rw [abs_of_nonpos (by linarith [C.lo])]
  ring

theorem dist_le (hs : |s - C.mid| ≤ 3) :
    dist (x + ray s) y ≤ 1 ↔ s ∈ Icc C.a C.b := by
  have ha : |C.a - C.mid| ≤ 3 := C.mid_diff.trans_le (by linarith [C.hi])
  rw [← C.dist_left, ← not_lt, C.dist_mono ha hs, not_lt, C.mid_diff, abs_le, mid, mem_Icc]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem dist_le_of_mem (hs : s ∈ Icc C.a C.b) : dist (x + ray s) y ≤ 1 :=
  (C.dist_le (by rw [mid, abs_le]; constructor <;> linarith [C.hi,hs.1,hs.2])).mpr hs

theorem dist_lt (hs : s ∈ Ioo C.a C.b) : dist (x + ray s) y < 1 := by
  have ha : |C.a - C.mid| ≤ 3 := C.mid_diff.trans_le (by linarith [C.hi])
  have h : |s - C.mid| < |C.a - C.mid| := by
    rw [C.mid_diff, abs_lt, mid]
    constructor <;> linarith [hs.1,hs.2]
  rw [← C.dist_left, C.dist_mono (h.le.trans ha) ha]
  exact h

theorem lift_le (hd : dist (x + ray s) y ≤ 1) : ∃ t ∈ Icc C.a C.b, ray t = ray s := by
  obtain ⟨t, ⟨ht, ht'⟩, h⟩ := exists_ray_eq_Ico (C.mid - 3) (norm_ray s)
  refine ⟨t, (C.dist_le (by rw [abs_le]; constructor <;> linarith)).mp ?_, h⟩
  rwa [h]

variable (i : Bool)

def angle (t : ℝ) : ℝ := cond i (C.b - t) (C.a + t)
def dir : ℂ := ray (C.angle i 0)

theorem inside (hl : 0 < t) (hu : t < C.b - C.a) :
    dist (x + ray (C.angle i t)) y < 1 := by
  apply C.dist_lt
  cases i <;> simp only [angle, cond, mem_Ioo] <;> constructor <;> linarith

theorem outside (hl : -(3/2) ≤ t) (hu : t < 0) :
    1 < dist (x + ray (C.angle i t)) y := by
  have h : |C.angle i t - C.mid| ≤ 3 := by
    cases i <;> simp only [angle, mid, cond, abs_le] <;> constructor <;> linarith [C.lo,C.hi]
  rw [← not_le, C.dist_le h]
  cases i <;> simp only [angle, cond, mem_Icc] <;> rintro ⟨_,_⟩ <;> linarith

theorem angle_lift (hd : dist (x + ray s) y ≤ 1) :
    ∃ t ∈ Icc 0 (C.b - C.a), ray (C.angle i t) = ray s := by
  obtain ⟨u, ⟨hl,hu⟩, h⟩ := C.lift_le hd
  cases i
  · exact ⟨u - C.a, ⟨by linarith, by linarith⟩, by simpa [angle]⟩
  · exact ⟨C.b - u, ⟨by linarith, by linarith⟩, by simpa [angle]⟩

theorem abs_angle_sub_angle : |C.angle i s - C.angle i t| = |s - t| := by
  cases i <;> simp [angle, abs_sub_comm]

theorem dist_dir : dist (x + C.dir i) y = 1 := by
  cases i
  · simpa [dir, angle] using C.dist_left
  · rw [dist_comm, dist_eq_norm, ← sub_sub, C.step]
    simp [dir, angle]

def flip : Cap y x where
  a := C.a + 3
  b := C.b + 3
  lo := by simpa using C.lo
  hi := by simpa using C.hi
  step := by rw [ray_add_three, ray_add_three, ← neg_add, ← C.step, neg_sub]

@[simp] theorem dir_flip : C.flip.dir i = -C.dir i := by
  cases i <;> simp [dir, angle, flip]

end Cap

end OAI.Geometry.PlaneColoring.Cover.Ribbon
