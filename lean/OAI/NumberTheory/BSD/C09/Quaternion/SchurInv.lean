module
public import OAI.NumberTheory.BSD.C09.Quaternion.Schur

/-!
# Quaternionic Schur complements: inversion and transformations

* Inverse formulas by blocks and for arbitrary partitions
  (`inv_block`, `inv_partition`, `inv_retained`).
* Woodbury update on the PD cone (`woodbury` and `update_inv`).
* Schur complement of a shear or a block congruence, including
  `schur_weight` for real diagonal rescaling.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.QHerm

open Function Sum
variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

section Inv
variable [DecidableEq κ] [DecidableEq η] [DecidableEq ι]

theorem inv_cong (A : QHerm κ) {M : Matrix κ κ ℍ} (h : IsUnit M) :
    (A.cong M)⁻¹ = A⁻¹.cong (Ring.inverse M)ᴴ := by
  have h' : IsUnit Mᴴ := h.star
  have h'' : Ring.inverse Mᴴ = (Ring.inverse M)ᴴ := by
    apply h'.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ h', ← Matrix.conjTranspose_mul,
      Ring.inverse_mul_cancel _ h, Matrix.conjTranspose_one]
  apply ext
  rw [inv_m, cong_m, cong_m, Ring.inverse_mul (.inr h'), Ring.inverse_mul (.inl h),
    h'', inv_m, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem inv_diagonal {w : κ → ℝ} (h : ∀ i, w i ≠ 0) :
    (diagonal w)⁻¹ = diagonal w⁻¹ := by
  apply ext
  apply (isUnit_diagonal h).mul_left_cancel
  rw [inv_m, Ring.mul_inverse_cancel _ (isUnit_diagonal h), ← diagonal_mul,
    show w * w⁻¹ = 1 from funext fun i => mul_inv_cancel₀ (h i),
    diagonal_one, one_m]

theorem inv_weight (A : QHerm κ) {w : κ → ℝ} (h : ∀ i, w i ≠ 0) :
    (A.weight w)⁻¹ = A⁻¹.weight w⁻¹ := by
  rw [weight_eq_cong, weight_eq_cong, inv_cong _ (isUnit_diagonal h), ← inv_m,
    inv_diagonal h, herm]

theorem inverse_shear (X : Matrix η κ ℍ) :
    Ring.inverse (shear X) = shear (-X) := by
  apply (isUnit_shear X).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ (isUnit_shear X), shear_mul, add_neg_cancel, shear_zero]

variable {A : QHerm κ} {B : Matrix κ η ℍ} {C : QHerm η}

theorem inv_block_zero (ha : IsUnit A.m) (hc : IsUnit C.m) :
    (A.block 0 C)⁻¹ = A⁻¹.block 0 C⁻¹ := by
  have e : (A.block 0 C).m * (A⁻¹.block 0 C⁻¹).m = 1 := by
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one, inv_m,
      Ring.mul_inverse_cancel _ ha, Ring.mul_inverse_cancel _ hc]
  have e' := congrArg Matrix.conjTranspose e
  rw [Matrix.conjTranspose_mul, herm, herm, Matrix.conjTranspose_one] at e'
  have hu := isUnit_iff_exists.mpr ⟨_, e, e'⟩
  apply ext
  apply hu.mul_left_cancel
  rw [inv_m, Ring.mul_inverse_cancel _ hu, e]

theorem cong_shear_adj (A : QHerm κ) (C : QHerm η) (X : Matrix η κ ℍ) :
    (A.block 0 C).cong (shear (-X))ᴴ =
      (A + C.cong Xᴴ).block (-(Xᴴ * C.m)) C := by
  apply ext
  simp [shear, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

theorem inv_block_of_unit (ha : IsUnit A.m) (hs : IsUnit (C - A⁻¹.cong Bᴴ).m) :
    (A.block B C)⁻¹ =
      let W := A⁻¹.m * B
      let Z := (C - A⁻¹.cong Bᴴ)⁻¹
      (A⁻¹ + Z.cong W).block (-(W * Z.m)) Z := by
  rw [block_factor ha, inv_cong _ (isUnit_shear _), inverse_shear,
    inv_block_zero ha hs, cong_shear_adj, Matrix.conjTranspose_mul, herm,
    Matrix.conjTranspose_conjTranspose]

theorem inv_block (h : (A.block B C).PD) :
    (A.block B C)⁻¹ =
      let W := A⁻¹.m * B
      let Z := (C - A⁻¹.cong Bᴴ)⁻¹
      (A⁻¹ + Z.cong W).block (-(W * Z.m)) Z := by
  obtain ⟨ha, hs⟩ := block_pd_iff_left.mp h
  exact inv_block_of_unit ha.isUnit hs.isUnit

variable {D : QHerm ι} {f : κ → ι} {g : η → ι}

theorem inv_partition (h : D.PD) (hfg : Bijective (Sum.elim f g)) :
    D⁻¹.submatrix (Sum.elim f g) =
      let W := (D.submatrix f)⁻¹.m * D.off f g
      let Z := (D.schur f g)⁻¹
      ((D.submatrix f)⁻¹ + Z.cong W).block (-(W * Z.m)) Z := by
  have hp := h.submatrix hfg.injective
  rw [submatrix_elim] at hp
  rw [submatrix_inv_bijective _ hfg, submatrix_elim, inv_block hp,
    off_conjTranspose, schur_eq]

omit [DecidableEq κ] in
theorem inv_retained (h : D.PD) (hfg : Bijective (Sum.elim f g)) :
    D⁻¹.submatrix g = (D.schur f g)⁻¹ := by
  classical
  exact congrArg (·.submatrix inr) (inv_partition h hfg)

theorem inv_eliminated (h : D.PD) (hfg : Bijective (Sum.elim f g)) :
    D⁻¹.submatrix f = (D.submatrix f)⁻¹ +
      (D.schur f g)⁻¹.cong ((D.submatrix f)⁻¹.m * D.off f g) :=
  congrArg (·.submatrix inl) (inv_partition h hfg)

theorem inv_off (h : D.PD) (hfg : Bijective (Sum.elim f g)) :
    D⁻¹.off f g = -((D.submatrix f)⁻¹.m * D.off f g * (D.schur f g)⁻¹.m) :=
  congrArg (·.off inl inr) (inv_partition h hfg)

omit [DecidableEq η] in
theorem inv_submatrix_le (h : D.PD) (hfg : Bijective (Sum.elim f g)) :
    (D.submatrix f)⁻¹ ≤ D⁻¹.submatrix f := by
  classical
  rw [inv_eliminated h hfg]
  exact le_add_of_nonneg_right (cong_nonneg (h.schur hfg.injective).inv.nonneg _)

/-- Woodbury for subtraction. -/
theorem woodbury (h : (A.block B C).PD) :
    (A - C⁻¹.cong B)⁻¹ = A⁻¹ + (C - A⁻¹.cong Bᴴ)⁻¹.cong (A⁻¹.m * B) := by
  have h₁ := inv_eliminated h bij_lr
  have h₂ := inv_retained h bij_rl
  rw [schur_block_inl] at h₁
  rw [schur_block_inr] at h₂
  exact h₂.symm.trans h₁

/-- Gaussian covariance update for installing a block of queries. -/
theorem update_inv (ha : A.PD) (hs : (C - A.cong Bᴴ).PD) :
    (A⁻¹ - C⁻¹.cong B)⁻¹ = A + (C - A.cong Bᴴ)⁻¹.cong (A.m * B) := by
  have hp : (A⁻¹.block B C).PD := by
    rw [block_pd_iff_left, ha.inv_inv]; exact ⟨ha.inv, hs⟩
  rw [woodbury hp, ha.inv_inv]

end Inv

section Cong

variable {D : QHerm (κ ⊕ η)}

theorem cong_block (A : QHerm κ) (B : Matrix κ η ℍ) (C : QHerm η)
    {κ' η' : Type*} (M : Matrix κ' κ ℍ) (P : Matrix η' η ℍ) :
    (A.block B C).cong (Matrix.fromBlocks M 0 0 P) =
      (A.cong M).block (M * B * Pᴴ) (C.cong P) := by
  apply ext
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]

variable [DecidableEq κ]

theorem schur_cong_block (D : QHerm (κ ⊕ η)) {M : Matrix κ κ ℍ}
    (hm : IsUnit M) {η' : Type*} (P : Matrix η' η ℍ) :
    (D.cong (Matrix.fromBlocks M 0 0 P)).schur inl inr = (D.schur inl inr).cong P := by
  have hx : Mᴴ * (Ring.inverse M)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Ring.inverse_mul_cancel _ hm, Matrix.conjTranspose_one]
  rw [asBlock D, cong_block, schur_block_inl, schur_block_inl, inv_cong _ hm]
  -- RHS composition through `η` (not the codomain index `η'`)
  rw [cong_cong, cong_sub, cong_cong,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.mul_assoc, hx, Matrix.mul_one]

variable [DecidableEq η]

theorem submatrix_cong_shear (D : QHerm (κ ⊕ η)) (X : Matrix η κ ℍ) :
    (D.cong (shear X)).submatrix inl = D.submatrix inl := by
  rw [asBlock D]
  ext i j : 2
  simp [shear, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

theorem schur_cong_shear (ha : IsUnit (D.submatrix inl).m) (X : Matrix η κ ℍ) :
    (D.cong (shear X)).schur inl inr = D.schur inl inr := by
  have factor := schur_factor ha inr
  rw [Sum.elim_inl_inr, submatrix_id] at factor
  conv_lhs => arg 1; arg 1; rw [factor]
  rw [cong_cong, shear_mul, cong_shear, schur_block_inl]
  generalize D.schur inl inr = C
  generalize X + D.off inr inl * (D.submatrix inl)⁻¹.m = Z
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, herm, ← cong_cong]
  have hc : (D.submatrix inl)⁻¹.cong (D.submatrix inl).m = D.submatrix inl := by
    apply ext
    rw [cong_m, herm, inv_m, Ring.mul_inverse_cancel _ ha, Matrix.one_mul]
  rw [hc, add_sub_cancel_left]

end Cong

section Weight

omit [Fintype ι] in
theorem schur_weight (D : QHerm ι) (f : κ → ι) (g : η → ι)
    {w : ι → ℝ} (hw : ∀ i, w (f i) ≠ 0) :
    (D.weight w).schur f g = (D.schur f g).weight (w ∘ g) := by
  classical
  change ((D.weight w).submatrix (Sum.elim f g)).schur inl inr =
    ((D.submatrix (Sum.elim f g)).schur inl inr).weight (w ∘ g)
  rw [submatrix_weight, weight_eq_cong, weight_eq_cong,
    show w ∘ Sum.elim f g = Sum.elim (w ∘ f) (w ∘ g) by ext (i|i) : 1 <;> rfl,
    ← block_diagonal, block_m, Matrix.conjTranspose_zero]
  exact schur_cong_block _ (isUnit_diagonal hw) _

theorem weight_pd_iff (D : QHerm ι) {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    (D.weight w).PD ↔ D.PD := by
  classical
  rw [weight_eq_cong, cong_pd_iff (isUnit_diagonal hw)]

end Weight

section Update

variable [DecidableEq κ] {A : QHerm κ} {x : QCol κ} {c : ℝ}

theorem inv_aug (h : (A.aug x c).PD) :
    (A.aug x c)⁻¹ =
      let d := (c - A⁻¹.eval x)⁻¹
      let y := A⁻¹.m * x
      (A⁻¹ + d • rankOne y).aug (-(d • y)) d := by
  unfold aug at *
  rw [inv_block h, ← schur_block_inl, ← aug, schur_aug_left, inv_scalar]
  dsimp only
  rw [cong_scalar, mul_scalar]

theorem update_pd [DecidableEq η] (ha : A.PD) (B : Matrix κ η ℍ) (C : QHerm η) :
    C.PD ∧ (A⁻¹ - C⁻¹.cong B).PD ↔ (C - A.cong Bᴴ).PD := by
  rw [← block_pd_iff_right, block_pd_iff_left, ha.inv_inv, and_iff_right ha.inv]

theorem update_scalar_pd (ha : A.PD) :
    0 < c ∧ (A⁻¹ - c⁻¹ • rankOne x).PD ↔ A.eval x < c := by
  rw [← aug_pd_iff_right, aug_pd_iff_left, ha.inv_inv, and_iff_right ha.inv]

theorem update_scalar_inv (ha : A.PD) (hc : A.eval x < c) :
    (A⁻¹ - c⁻¹ • rankOne x)⁻¹ = A + (c - A.eval x)⁻¹ • rankOne (A.m * x) := by
  have hp : (A⁻¹.aug x c).PD :=
    aug_pd_iff_left.mpr ⟨ha.inv, by rwa [ha.inv_inv]⟩
  have he := inv_retained hp bij_rl
  rw [inv_aug hp, ha.inv_inv, schur_aug_right] at he
  exact he.symm

end Update
end OAI.NumberTheory.BSD.QHerm
