module

public import OAI.NumberTheory.BirchSwinnertonDyer.Loose
public import OAI.NumberTheory.BirchSwinnertonDyer.Cone

/-!
# Shifted lattices and CAT interpolation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology

open CAT
variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}


section Pair

variable [Zero X] [Based X]

lemma pair_shift_left (t : ℝ) (x y : X) :
    pair (shift t x) y = pair x y + t * vol y := by
  unfold pair
  rw [dist_sq_shift_right, dist_sq_shift, vol_zero]
  ring

lemma pair_shift_right (t : ℝ) (x y : X) :
    pair x (shift t y) = pair x y + t * vol x := by
  rw [CAT.pair_comm, pair_shift_left, CAT.pair_comm y]

end Pair

variable [CAT0 X]

lemma vol_mix (ht : t ∈ Icc 0 1) (x y : X) :
    vol (mix t x y) = (1-t)*vol x + t*vol y := by
  have h (s : ℝ) := dist_mix_sq_le ht (shift s (mix t x y)) x y
  have hn (s : ℝ) : 0 ≤ s * (vol (mix t x y) - ((1-t)*vol x + t*vol y)) := by
    specialize h s
    simp only [dist_sq_shift, dist_self] at h
    rw [dist_comm _ x, (isMix_mix ht x y).left, (isMix_mix ht x y).right] at h
    linarith only [h]
  linarith only [hn 1, hn (-1)]

lemma vol_mid (x y : X) : vol (mid x y) = (vol x + vol y)/2 := by
  rw [mid, vol_mix in_half]
  ring

lemma mix_shift_right (ht : t ∈ Icc 0 1) (s : ℝ) (x y : X) :
    mix t x (shift s y) = shift (t*s) (mix t x y) := by
  let p := shift (t*s) (mix t x y)
  have h : dist p (mix t x (shift s y)) ^ 2 ≤ 0 := by
    refine (dist_mix_sq_le ht p x (shift s y)).trans_eq ?_
    unfold p
    rw [dist_sq_shift, dist_sq_shift, dist_sq_shift_right, dist_sq_shift_right,
      vol_shift, vol_mix ht, dist_comm (mix t x y) x,
      (isMix_mix ht x y).left, (isMix_mix ht x y).right]
    ring
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))).symm

lemma mix_shift_left (ht : t ∈ Icc 0 1) (s : ℝ) (x y : X) :
    mix t (shift s x) y = shift ((1-t)*s) (mix t x y) := by
  rw [← mix_flip, mix_shift_right (in_flip ht), mix_flip]

lemma mix_shift_shift (ht : t ∈ Icc 0 1) (r s : ℝ) (x y : X) :
    mix t (shift r x) (shift s y) = shift ((1-t)*r+t*s) (mix t x y) := by
  rw [mix_shift_left ht, mix_shift_right ht, shift_shift]

private lemma mix_mono_aux (ht : t ∈ Icc 0 1) (hx : x ≤ z) (hy : y ≤ w) :
    mix t x y ≤ mix t z w := by
  let p := mix t x y
  let q := mix t z w
  have hp : IsMix t x y p := isMix_mix ht x y
  have hq : IsMix t z w q := isMix_mix ht z w
  have h₁ := mul_le_mul_of_nonneg_left (dist_sq_sort p q x z) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (dist_sq_sort p q y w) ht.1
  rw [inf_eq_left.mpr hx, sup_eq_right.mpr hx,
    dist_comm p x, dist_comm q z, hp.left, hq.left] at h₁
  rw [inf_eq_left.mpr hy, sup_eq_right.mpr hy, hp.right, hq.right] at h₂
  have h : dist (p ⊓ q) p ^ 2 ≤ 0 := by
    linarith only [hp.dist_sq_le ht (p ⊓ q), hq.dist_sq_le ht (p ⊔ q), h₁, h₂,
      sq_nonneg (dist (p ⊔ q) q)]
  exact inf_eq_left.mp (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))

lemma mix_mono (t : ℝ) (hx : x ≤ z) (hy : y ≤ w) : mix t x y ≤ mix t z w := by
  simpa using mix_mono_aux (clip_mem t) hx hy

lemma mid_mono (hx : x ≤ z) (hy : y ≤ w) : mid x y ≤ mid z w := mix_mono _ hx hy

lemma inf_le_mix (t : ℝ) (x y : X) : x ⊓ y ≤ mix t x y := by
  simpa using mix_mono t (show x ⊓ y ≤ x from inf_le_left) (show x ⊓ y ≤ y from inf_le_right)

lemma mix_le_sup (t : ℝ) (x y : X) : mix t x y ≤ x ⊔ y := by
  simpa using mix_mono t (show x ≤ x ⊔ y from le_sup_left) (show y ≤ x ⊔ y from le_sup_right)

/-- Two-ray lower bound. -/
lemma mix_above (ht : t ∈ Icc 0 1) (s : ℝ) (x y : X) :
    shift (t*s) x ⊓ shift (-(1-t)*s) y ≤ mix t x y := by
  simpa only [mix_shift_shift ht, show (1-t)*(t*s) + t*(-(1-t)*s) = 0 by ring, shift_zero]
    using inf_le_mix t (shift (t*s) x) (shift (-(1-t)*s) y)

variable [Zero X] [IsCone X]

private lemma scale_le_scale_small (ht : 0 < t) (ht1 : t ≤ 1) :
    scale t x ≤ scale t y ↔ x ≤ y := by
  have mono : Monotone (scale t : X → X) := by
    intro x y h
    rw [← mix_zero_eq_scale ⟨ht.le,ht1⟩, ← mix_zero_eq_scale ⟨ht.le,ht1⟩]
    exact mix_mono _ le_rfl h
  exact ⟨le_reflect mono ht (fun a b => (dist_scale_scale ht.le a b).le)
    (dist_scale_scale ht.le ..), fun h => mono h⟩

omit [Lattice X] [Shifted X] [Loose X] in
lemma scale_inv_scale (ht : 0 < t) (x : X) : scale t⁻¹ (scale t x) = x := by
  rw [scale_scale (inv_nonneg.mpr ht.le) ht.le, inv_mul_cancel₀ ht.ne', scale_one]


lemma scale_le_scale_iff (ht : 0 < t) : scale t x ≤ scale t y ↔ x ≤ y := by
  rcases le_total t 1 with h|h
  · exact scale_le_scale_small ht h
  rw [← scale_le_scale_small (inv_pos.mpr ht) (inv_le_one_of_one_le₀ h),
    scale_inv_scale ht, scale_inv_scale ht]

def scaleIso (t : ℝ) (ht : 0 < t) : X ≃o X where
  toFun := scale t
  invFun := scale t⁻¹
  left_inv := scale_inv_scale ht
  right_inv x := by simpa using scale_inv_scale (inv_pos.mpr ht) x
  map_rel_iff' := scale_le_scale_iff ht

lemma scale_mono (t : ℝ) (h : x ≤ y) : scale t x ≤ scale t y := by
  rcases lt_or_ge 0 t with ht|ht
  · exact (scale_le_scale_iff ht).mpr h
  · simp [scale_nonpos ht]

lemma scale_sup (t : ℝ) (x y : X) : scale t (x ⊔ y) = scale t x ⊔ scale t y := by
  rcases lt_or_ge 0 t with ht|ht
  · exact (scaleIso t ht).map_sup ..
  · simp [scale_nonpos ht]

lemma scale_inf (t : ℝ) (x y : X) : scale t (x ⊓ y) = scale t x ⊓ scale t y := by
  rcases lt_or_ge 0 t with ht|ht
  · exact (scaleIso t ht).map_inf ..
  · simp [scale_nonpos ht]

lemma plus_mono (hx : x ≤ z) (hy : y ≤ w) : plus x y ≤ plus z w :=
  scale_mono _ (mid_mono hx hy)

lemma scale_shift (ht : 0 ≤ t) (s : ℝ) (x : X) :
    scale t (shift s x) = shift (t*s) (scale t x) := by
  have small {t : ℝ} (ht : t ∈ Icc 0 1) (s : ℝ) (x : X) :
      scale t (shift s x) = shift (t*s) (scale t x) := by
    rw [← mix_zero_eq_scale ht, mix_shift_right ht, mix_zero_eq_scale ht]
  rcases le_total t 1 with h|h
  · exact small ⟨ht,h⟩ ..
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one h
  apply scale_injective (inv_pos.mpr ht')
  rw [scale_inv_scale ht', small ⟨inv_nonneg.mpr ht, inv_le_one_of_one_le₀ h⟩,
    scale_inv_scale ht', inv_mul_cancel_left₀ ht'.ne']

lemma plus_shift_left (t : ℝ) (x y : X) : plus (shift t x) y = shift t (plus x y) := by
  unfold plus mid
  rw [mix_shift_left in_half, scale_shift (by norm_num)]
  congr 1
  ring

lemma plus_shift_right (t : ℝ) (x y : X) : plus x (shift t y) = shift t (plus x y) := by
  rw [plus_comm, plus_shift_left, plus_comm y]

variable [Based X]

lemma vol_scale (ht : 0 ≤ t) (x : X) : vol (scale t x) = t * vol x := by
  simpa [pair_shift_right] using pair_scale_left ht x (shift 1 0)

@[simp] lemma vol_plus (x y : X) : vol (plus x y) = vol x + vol y := by
  rw [plus, vol_scale (by norm_num), vol_mid]
  ring

lemma gap_scale_scale (ht : 0 ≤ t) (x y : X) :
    gap (scale t x) (scale t y) = t * gap x y := by
  rw [gap, ← scale_sup, vol_scale ht, vol_scale ht, gap, mul_sub]

omit [Based X]

lemma scale_nonneg (t : ℝ) (hx : 0 ≤ x) : 0 ≤ scale t x := by simpa using scale_mono t hx

lemma scale_of_nonpos (t : ℝ) (hx : x ≤ 0) : scale t x ≤ 0 := by simpa using scale_mono t hx

lemma scale_mono_nonneg (hx : 0 ≤ x) (hst : s ≤ t) : scale s x ≤ scale t x := by
  rcases le_total s 0 with h|h
  · rw [scale_nonpos h]
    exact scale_nonneg _ hx
  conv_rhs => rw [← sub_add_cancel t s, scale_add (sub_nonneg.mpr hst) h]
  simpa using plus_mono (scale_nonneg (t-s) hx) (le_refl (scale s x))

lemma scale_anti_nonpos (hx : x ≤ 0) (hst : s ≤ t) : scale t x ≤ scale s x := by
  rcases le_total s 0 with h|h
  · rw [scale_nonpos h]
    exact scale_of_nonpos _ hx
  conv_lhs => rw [← sub_add_cancel t s, scale_add (sub_nonneg.mpr hst) h]
  simpa using plus_mono (scale_of_nonpos (t-s) hx) (le_refl (scale s x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
