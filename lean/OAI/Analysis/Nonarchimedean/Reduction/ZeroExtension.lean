module

public import OAI.Analysis.Nonarchimedean.Reduction

/-!
# Reduction extended by zero

This file collects elementary lemmas to streamline coordinatewise reduction
calculations when the inputs are supplied as elements of a ring `R` rather
than of its unit ball `UnitBall R`. The map `residue : R → ResidueRing R` is extended by zero
outside the unit ball. For calculations in `UnitBall R` directly, use `ResidueRing.mk`.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.Reduction

section Ring

variable {R S : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [SeminormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]
  {x y : R}

/-- Reduction on the unit ball; zero elsewhere. -/
@[no_expose]
def residue (x : R) : ResidueRing R :=
  if h : ‖x‖ ≤ 1 then ResidueRing.mk ⟨x, h⟩ else 0

@[simp]
theorem residue_coe (x : UnitBall R) : residue (x : R) = ResidueRing.mk x :=
  dite_eq_left x.norm_le

theorem residue_of_le (hx : ‖x‖ ≤ 1) : residue x = ResidueRing.mk ⟨x, hx⟩ :=
  dite_eq_left hx

theorem residue_of_gt (hx : 1 < ‖x‖) : residue x = 0 :=
  dite_eq_right hx.not_ge

theorem exists_residue (a : ResidueRing R) : ∃ x, ‖x‖ ≤ 1 ∧ residue x = a := by
  obtain ⟨x, rfl⟩ := ResidueRing.mk_surjective a
  exact ⟨_, x.norm_le, residue_coe _⟩

theorem residue_eq_residue (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    residue x = residue y ↔ ‖x - y‖ < 1 := by
  rw [residue_of_le hx, residue_of_le hy]
  exact ResidueRing.mk_eq_mk

theorem residue_eq_zero (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_of_le hx]
  exact ResidueRing.mk_eq_zero

theorem residue_ne_zero : residue x ≠ 0 ↔ ‖x‖ = 1 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [residue_of_le hx]
    exact ResidueRing.mk_ne_zero
  · simp only [residue_of_gt hx, ne_eq, not_true_eq_false, false_iff]
    exact hx.ne'

@[simp]
theorem residue_zero : residue (0 : R) = 0 :=
  (residue_coe 0).trans (map_zero _)

@[simp]
theorem residue_one : residue (1 : R) = 1 :=
  (residue_coe 1).trans (map_one _)

@[simp]
theorem residue_neg (x : R) : residue (-x) = -residue x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [residue_of_le hx, ← map_neg]
    rw [← residue_coe]
    rfl
  · rw [residue_of_gt hx, residue_of_gt (by rwa [norm_neg]), neg_zero]

theorem residue_add (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_add]
  rw [← residue_coe]
  rfl

theorem residue_sub (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_sub]
  rw [← residue_coe]
  rfl

theorem residue_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  rw [residue_of_le hx, residue_of_le hy, ← map_mul]
  rw [← residue_coe]
  rfl

theorem residue_pow (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  rw [residue_of_le hx, ← map_pow]
  rw [← residue_coe]
  rfl

theorem residue_map (f : R →+*₁ S) (hx : ‖x‖ ≤ 1) :
    residue (f x) = ResidueRing.map f (residue x) := by
  rw [residue_of_le hx, Reduction.map_mk]
  rw [← residue_coe]
  rfl

theorem residue_map_of_isometry (f : R →+*₁ S) (hf : Isometry f) (x : R) :
    residue (f x) = ResidueRing.map f (residue x) := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact residue_map f hx
  · rw [residue_of_gt hx, map_zero]
    exact residue_of_gt (by rwa [hf.norm_map_of_map_zero (map_zero _)])

theorem residue_sum {ι : Type*} {s : Finset ι} {x : ι → R} (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    residue (∑ i ∈ s, x i) = ∑ i ∈ s, residue (x i) := by
  let y (i : s) : UnitBall R := ⟨_, hx i i.2⟩
  rw [← Finset.sum_attach, ← Finset.sum_attach s (fun i => residue (x i))]
  change residue (∑ i ∈ _, UnitBall.coe (y i)) = ∑ i ∈ _, residue ((y i : UnitBall R) : R)
  rw [← map_sum, UnitBall.coe_apply, residue_coe, map_sum]
  simp only [residue_coe]

theorem residue_prod {ι : Type*} {s : Finset ι} {x : ι → R} (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    residue (∏ i ∈ s, x i) = ∏ i ∈ s, residue (x i) := by
  let y (i : s) : UnitBall R := ⟨_, hx i i.2⟩
  rw [← Finset.prod_attach, ← Finset.prod_attach s (fun i => residue (x i))]
  change residue (∏ i ∈ _, UnitBall.coe (y i)) = ∏ i ∈ _, residue ((y i : UnitBall R) : R)
  rw [← map_prod, UnitBall.coe_apply, residue_coe, map_prod]
  simp only [residue_coe]

end Ring

section Field

variable {R : Type*} [NormedField R] [IsUltrametricDist R]

theorem residue_pow' (x : R) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  rcases le_or_gt ‖x‖ 1 with h | h
  · exact residue_pow h n
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [residue_of_gt h, zero_pow hn,
        residue_of_gt (by simpa only [norm_pow] using one_lt_pow₀ h hn)]

@[simp]
theorem residue_inv (x : R) : residue (x⁻¹) = (residue x)⁻¹ := by
  by_cases hx : residue x = 0
  · rw [hx, inv_zero]
    by_contra h
    apply (residue_ne_zero.mpr _ : residue x ≠ 0) hx
    simpa [norm_inv] using residue_ne_zero.mp h
  · have h := residue_ne_zero.mp hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [h])
    apply eq_inv_of_mul_eq_one_left
    rw [← residue_mul (by simp [h]) h.le, inv_mul_cancel₀ hx0, residue_one]

theorem residue_div {x y : R} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) :
    residue (x / y) = residue x / residue y := by
  rw [div_eq_mul_inv, residue_mul hx (by simp [hy]), residue_inv, div_eq_mul_inv]

end Field

section Pi

variable {R S ι : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [SeminormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

theorem residue_comp_ball (x : ι → UnitBall R) : residue ∘ UnitBall.coe ∘ x = ResidueRing.mk ∘ x :=
  funext fun i => residue_coe (x i)

variable [Fintype ι] {x y : ι → R}

theorem norm_ball_comp (x : ι → UnitBall R) : ‖UnitBall.coe ∘ x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (x i).norm_le

theorem exists_ball_comp (hx : ‖x‖ ≤ 1) :
    ∃ y : ι → UnitBall R, UnitBall.coe ∘ y = x :=
  ⟨fun i => ⟨_, (norm_le_pi_norm x i).trans hx⟩, rfl⟩

theorem residue_comp_map (f : R →+*₁ S) (hx : ‖x‖ ≤ 1) :
    residue ∘ f ∘ x = ResidueRing.map f ∘ residue ∘ x :=
  funext fun i => residue_map f ((norm_le_pi_norm x i).trans hx)

theorem residue_comp_eq_residue_comp (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    residue ∘ x = residue ∘ y ↔ ‖x - y‖ < 1 := by
  rw [funext_iff, pi_norm_lt_iff zero_lt_one]
  exact forall_congr' fun i =>
    residue_eq_residue ((norm_le_pi_norm x i).trans hx) ((norm_le_pi_norm y i).trans hy)

end Pi

end OAI.Analysis.Nonarchimedean.Reduction
