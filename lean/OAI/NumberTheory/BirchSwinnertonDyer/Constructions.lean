module

public import OAI.NumberTheory.BirchSwinnertonDyer.Norm
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! Isometries, submatrices, Kronecker products, and block sums
for operator norm and row volume. Isometry convention `Aᴴ * A = 1`. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.Matrix

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Matrix

open BSD.Ad
open scoped Matrix.Norms.L2Operator Kronecker
variable {m n l p : Type*}

theorem opNorm_conjTranspose_mul_self [Fintype m] [Finite n] (A : Matrix m n ℂ) :
    (Aᴴ * A).opNorm = A.opNorm ^ 2 := by
  classical
  let := Fintype.ofFinite n
  rw [opNorm_eq_norm, opNorm_eq_norm, l2_opNorm_conjTranspose_mul_self, sq]

theorem opNorm_mul_conjTranspose [Finite m] [Fintype n] (A : Matrix m n ℂ) :
    (A * Aᴴ).opNorm = A.opNorm ^ 2 := by
  simpa using Aᴴ.opNorm_conjTranspose_mul_self

section
variable [Fintype m] [Finite n] [DecidableEq n]

theorem opNorm_le_one_of_iso {A : Matrix m n ℂ} (h : Aᴴ * A = 1) :
    A.opNorm ≤ 1 := by
  rw [← sq_le_sq₀ A.opNorm_nonneg zero_le_one, ← opNorm_conjTranspose_mul_self, h, one_pow]
  exact opNorm_one_le

theorem opNorm_eq_one_of_iso [Nonempty n] {A : Matrix m n ℂ} (h : Aᴴ * A = 1) :
    A.opNorm = 1 := by
  rw [← sq_eq_sq₀ A.opNorm_nonneg zero_le_one, ← opNorm_conjTranspose_mul_self, h, one_pow]
  exact opNorm_one

theorem opNorm_le_one_of_coiso {A : Matrix n m ℂ} (h : A * Aᴴ = 1) :
    A.opNorm ≤ 1 := by
  rw [← opNorm_conjTranspose]
  exact opNorm_le_one_of_iso (by simpa)

theorem opNorm_eq_one_of_coiso [Nonempty n] {A : Matrix n m ℂ} (h : A * Aᴴ = 1) :
    A.opNorm = 1 := by
  rw [← opNorm_conjTranspose]
  exact opNorm_eq_one_of_iso (by simpa)

end

section
variable [Fintype m] [Fintype n] [Finite l] [DecidableEq n]

theorem opNorm_mul_of_iso {A : Matrix m n ℂ} (h : Aᴴ * A = 1) (B : Matrix n l ℂ) :
    (A * B).opNorm = B.opNorm := by
  rw [← sq_eq_sq₀ (opNorm_nonneg _) B.opNorm_nonneg, ← opNorm_conjTranspose_mul_self,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, h, Matrix.one_mul,
    opNorm_conjTranspose_mul_self]

theorem opNorm_mul_of_coiso (A : Matrix l n ℂ) {B : Matrix n m ℂ} (h : B * Bᴴ = 1) :
    (A * B).opNorm = A.opNorm := by
  rw [← opNorm_conjTranspose, conjTranspose_mul, opNorm_mul_of_iso (A := Bᴴ) (by simpa),
    opNorm_conjTranspose]

theorem l2_mulVec_of_iso {A : Matrix m n ℂ} (h : Aᴴ * A = 1) (x : n → ℂ) :
    l2 (A *ᵥ x) = l2 x := by
  apply le_antisymm
  · exact (A.l2_mulVec_le x).trans (mul_le_of_le_one_left (l2_nonneg _) (opNorm_le_one_of_iso h))
  · have u := Aᴴ.l2_mulVec_le (A *ᵥ x)
    rw [mulVec_mulVec, h, one_mulVec, opNorm_conjTranspose] at u
    exact u.trans (mul_le_of_le_one_left (l2_nonneg _) (opNorm_le_one_of_iso h))

theorem l2_vecMul_of_coiso {A : Matrix n m ℂ} (h : A * Aᴴ = 1) (x : n → ℂ) :
    l2 (x ᵥ* A) = l2 x := by
  rw [← l2_star, star_vecMul, l2_mulVec_of_iso (A := Aᴴ) (by simpa), l2_star]

theorem opNorm_le_one_unitary (U : unitaryGroup n ℂ) : opNorm (U : Matrix n n ℂ) ≤ 1 :=
  opNorm_le_one_of_iso U.property.1

theorem opNorm_unitary [Nonempty n] (U : unitaryGroup n ℂ) : opNorm (U : Matrix n n ℂ) = 1 :=
  opNorm_eq_one_of_iso U.property.1

@[simp]
theorem opNorm_unitary_mul (U : unitaryGroup n ℂ) (A : Matrix n l ℂ) :
    ((U : Matrix n n ℂ) * A).opNorm = A.opNorm :=
  opNorm_mul_of_iso U.property.1 A

@[simp]
theorem opNorm_mul_unitary (A : Matrix l n ℂ) (U : unitaryGroup n ℂ) :
    (A * (U : Matrix n n ℂ)).opNorm = A.opNorm :=
  opNorm_mul_of_coiso A U.property.2

end

section
variable [Finite m] [Finite n] [Finite l] [Finite p]

private theorem opNorm_sub_rows (A : Matrix m n ℂ) {f : l → m} (hf : Function.Injective f) :
    (A.submatrix f id).opNorm ≤ A.opNorm := by
  let := Fintype.ofFinite n
  exact (opNorm_le_iff _ A.opNorm_nonneg).mpr fun x =>
    (l2_comp_injective hf (A *ᵥ x)).trans (A.l2_mulVec_le x)

theorem opNorm_submatrix_le (A : Matrix m n ℂ) {f : l → m} {g : p → n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (A.submatrix f g).opNorm ≤ A.opNorm := by
  apply le_trans _ (A.opNorm_sub_rows hf)
  rw [← opNorm_transpose, ← opNorm_transpose (A.submatrix f id)]
  exact (A.submatrix f id)ᵀ.opNorm_sub_rows hg

@[simp]
theorem opNorm_submatrix_equiv (A : Matrix m n ℂ) (f : l ≃ m) (g : p ≃ n) :
    (A.submatrix f g).opNorm = A.opNorm := by
  apply le_antisymm (A.opNorm_submatrix_le f.injective g.injective)
  simpa [submatrix_submatrix] using
    (A.submatrix f g).opNorm_submatrix_le f.symm.injective g.symm.injective

theorem opNorm_reindex (f : m ≃ l) (g : n ≃ p) (A : Matrix m n ℂ) :
    (reindex f g A).opNorm = A.opNorm :=
  A.opNorm_submatrix_equiv f.symm g.symm

theorem opNorm_fromBlocks_zero₁₂₂₁ (A : Matrix m n ℂ) (B : Matrix l p ℂ) :
    (fromBlocks A 0 0 B).opNorm = max A.opNorm B.opNorm := by
  apply le_antisymm
  · let := Fintype.ofFinite n
    let := Fintype.ofFinite p
    let := Fintype.ofFinite m
    let := Fintype.ofFinite l
    let r := max A.opNorm B.opNorm
    have hr : 0 ≤ r := A.opNorm_nonneg.trans (le_max_left ..)
    apply (opNorm_le_iff _ hr).mpr
    intro x
    simp only [fromBlocks_mulVec, zero_mulVec, zero_add, add_zero]
    rw [← sq_le_sq₀ (l2_nonneg _) (mul_nonneg hr (l2_nonneg _)), mul_pow,
      l2_sq, l2_sq, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add]
    refine add_le_add ?_ ?_
    · change (∑ i, ‖(A *ᵥ (x ∘ Sum.inl)) i‖ ^ 2) ≤
        r ^ 2 * ∑ i, ‖(x ∘ Sum.inl) i‖ ^ 2
      rw [← l2_sq, ← l2_sq, ← mul_pow]
      exact pow_le_pow_left₀ (l2_nonneg _) ((A.opNorm_le_iff hr).mp (le_max_left ..) _) _
    · change (∑ i, ‖(B *ᵥ (x ∘ Sum.inr)) i‖ ^ 2) ≤
        r ^ 2 * ∑ i, ‖(x ∘ Sum.inr) i‖ ^ 2
      rw [← l2_sq, ← l2_sq, ← mul_pow]
      exact pow_le_pow_left₀ (l2_nonneg _) ((B.opNorm_le_iff hr).mp (le_max_right ..) _) _
  · exact max_le
      ((fromBlocks A 0 0 B).opNorm_submatrix_le Sum.inl_injective Sum.inl_injective)
      ((fromBlocks A 0 0 B).opNorm_submatrix_le Sum.inr_injective Sum.inr_injective)

end

section
variable {m' n' : l → Type*}

/-- L² of a dependent vector. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.l2_sigma_sq [Fintype l] [∀ i, Finite (n' i)] (x : (Σ i, n' i) → ℂ) :
    l2 x ^ 2 = ∑ i, l2 (fun j => x ⟨i, j⟩) ^ 2 := by
  let : ∀ i, Fintype (n' i) := fun _ => Fintype.ofFinite _
  simp [l2_sq, Fintype.sum_sigma]

theorem blockDiagonal'_mulVec_mk [Fintype l] [DecidableEq l] [∀ i, Fintype (n' i)]
    (A : ∀ i, Matrix (m' i) (n' i) ℂ) (x : (Σ i, n' i) → ℂ) (i j) :
    (blockDiagonal' A *ᵥ x) ⟨i, j⟩ = (A i *ᵥ (fun k => x ⟨i, k⟩)) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro k _ hk; simp [blockDiagonal'_apply, Ne.symm hk]

theorem opNorm_blockDiagonal'_le_iff [Finite l] [DecidableEq l]
    [∀ i, Finite (m' i)] [∀ i, Finite (n' i)]
    (A : ∀ i, Matrix (m' i) (n' i) ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (blockDiagonal' A).opNorm ≤ r ↔ ∀ i, (A i).opNorm ≤ r := by
  constructor
  · intro h i
    have e : (blockDiagonal' A).submatrix (Sigma.mk i) (Sigma.mk i) = A i := by ext; simp
    rw [← e]
    exact ((blockDiagonal' A).opNorm_submatrix_le
      (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h)).trans h
  intro h
  let := Fintype.ofFinite l
  let : ∀ i, Fintype (n' i) := fun _ => Fintype.ofFinite _
  apply (opNorm_le_iff _ hr).mpr
  intro x
  rw [← sq_le_sq₀ (l2_nonneg _) (mul_nonneg hr (l2_nonneg _)), mul_pow,
    l2_sigma_sq, l2_sigma_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [blockDiagonal'_mulVec_mk]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (l2_nonneg _) (((A i).opNorm_le_iff hr).mp (h i) _) _

end

theorem l2_vec [Finite m] [Finite n] (A : Matrix m n ℂ) : l2 A.vec = A.hsNorm :=
  A.hsNorm_transpose

theorem opNorm_kronecker_le [Finite m] [Finite n] [Finite l] [Finite p]
    (A : Matrix m n ℂ) (B : Matrix l p ℂ) :
    (A ⊗ₖ B).opNorm ≤ A.opNorm * B.opNorm := by
  let := Fintype.ofFinite n
  let := Fintype.ofFinite p
  apply (opNorm_le_iff _ (mul_nonneg A.opNorm_nonneg B.opNorm_nonneg)).mpr
  intro x
  let X : Matrix p n ℂ := of fun i j => x (j,i)
  have e : (A ⊗ₖ B) *ᵥ X.vec = (B * X * Aᵀ).vec := B.kronecker_mulVec_vec X A
  rw [show x = X.vec by rfl, e, l2_vec, l2_vec, mul_assoc]
  refine ((B * X).hsNorm_mul_le_right Aᵀ).trans ?_
  rw [A.opNorm_transpose, mul_comm]
  exact mul_le_mul_of_nonneg_left (B.hsNorm_mul_le_left X) A.opNorm_nonneg

theorem mul_opNorm_le [Finite m] [Fintype n] (A : Matrix m n ℂ) (s : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, s * l2 (A *ᵥ x) ≤ r * l2 x) :
    s * A.opNorm ≤ r := by
  rcases le_or_gt s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs A.opNorm_nonneg).trans hr
  rw [← le_div_iff₀' hs]
  refine (A.opNorm_le_iff (div_nonneg hr hs.le)).mpr fun x => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hs]
  exact h x

theorem kronecker_mulVec_pure [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix l p ℂ)
    (x : n → ℂ) (y : p → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun z => x z.1 * y z.2) =
      fun z => (A *ᵥ x) z.1 * (B *ᵥ y) z.2 := by
  funext z
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

@[simp]
theorem opNorm_kronecker [Finite m] [Finite n] [Finite l] [Finite p]
    (A : Matrix m n ℂ) (B : Matrix l p ℂ) :
    (A ⊗ₖ B).opNorm = A.opNorm * B.opNorm := by
  apply le_antisymm (A.opNorm_kronecker_le B)
  let := Fintype.ofFinite n
  let := Fintype.ofFinite p
  refine B.mul_opNorm_le _ (opNorm_nonneg _) fun y => ?_
  rw [mul_comm]
  refine A.mul_opNorm_le _ (mul_nonneg (opNorm_nonneg _) (l2_nonneg _)) fun x => ?_
  rw [mul_comm, mul_right_comm, mul_assoc]
  simpa only [kronecker_mulVec_pure, l2_prod] using
    (A ⊗ₖ B).l2_mulVec_le (fun z => x z.1 * y z.2)

section
/-! Elementary row-volume identities. -/
variable [Fintype m] [Fintype n] [Fintype l] [Fintype p] [DecidableEq m]

@[fun_prop]
theorem continuous_rdet : Continuous (rdet : Matrix m n ℂ → ℝ) := by
  unfold rdet; fun_prop

theorem rdet_nonneg (A : Matrix m n ℂ) : 0 ≤ A.rdet := Real.sqrt_nonneg _

theorem rdet_sq (A : Matrix m n ℂ) : A.rdet ^ 2 = ‖(A * Aᴴ).det‖ :=
  Real.sq_sqrt (norm_nonneg _)

theorem rdet_square (A : Matrix m m ℂ) : A.rdet = ‖A.det‖ := by
  unfold rdet
  rw [det_mul, det_conjTranspose, norm_mul, norm_star, ← sq, Real.sqrt_sq (norm_nonneg _)]

theorem rdet_diagonal (x : m → ℂ) :
    (diagonal x).rdet = ∏ i, ‖x i‖ := by simp [rdet_square]

@[simp] theorem rdet_one : (1 : Matrix m m ℂ).rdet = 1 := by simp [rdet_square]

theorem rdet_of_coiso {A : Matrix m n ℂ} (h : A * Aᴴ = 1) :
    A.rdet = 1 := by simp [rdet, h]

@[simp] theorem rdet_unitary (U : unitaryGroup m ℂ) :
    (U : Matrix m m ℂ).rdet = 1 := rdet_of_coiso U.property.2

theorem rdet_mul_of_coiso [DecidableEq n] (A : Matrix m n ℂ)
    {B : Matrix n l ℂ} (h : B * Bᴴ = 1) :
    (A * B).rdet = A.rdet := by
  unfold rdet
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, h, Matrix.one_mul]

theorem rdet_mul (A : Matrix m m ℂ) (B : Matrix m n ℂ) :
    (A * B).rdet = A.rdet * B.rdet := by
  rw [← sq_eq_sq₀ (rdet_nonneg _) (mul_nonneg A.rdet_nonneg B.rdet_nonneg),
    mul_pow, rdet_sq, rdet_sq, rdet_sq,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B,
    det_mul, det_mul _ Aᴴ, det_mul A]
  simp only [norm_mul]
  ring

theorem rdet_submatrix_equiv [DecidableEq l] (A : Matrix m n ℂ) (f : l ≃ m) (g : p ≃ n) :
    (A.submatrix f g).rdet = A.rdet := by
  unfold rdet
  rw [conjTranspose_submatrix, submatrix_mul_equiv, det_submatrix_equiv_self]

theorem rdet_mul_of_card [DecidableEq n] (A : Matrix m n ℂ) (B : Matrix n l ℂ)
    (h : Fintype.card m = Fintype.card n) :
    (A * B).rdet = A.rdet * B.rdet := by
  let f := Fintype.equivOfCardEq h
  rw [← A.rdet_submatrix_equiv (Equiv.refl m) f,
    ← B.rdet_submatrix_equiv f (Equiv.refl l), ← rdet_mul, submatrix_mul_equiv,
    rdet_submatrix_equiv]

theorem rdet_fromBlocks_zero₁₂₂₁ [DecidableEq l] (A : Matrix m n ℂ) (B : Matrix l p ℂ) :
    (fromBlocks A 0 0 B).rdet = A.rdet * B.rdet := by
  unfold rdet
  rw [fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [Real.sqrt_mul (norm_nonneg _)]

theorem rdet_kronecker [DecidableEq l] (A : Matrix m n ℂ) (B : Matrix l p ℂ) :
    (A ⊗ₖ B).rdet = A.rdet ^ Fintype.card l * B.rdet ^ Fintype.card m := by
  rw [← sq_eq_sq₀ (rdet_nonneg _)
      (mul_nonneg (pow_nonneg A.rdet_nonneg _) (pow_nonneg B.rdet_nonneg _)),
    rdet_sq, conjTranspose_kronecker, ← mul_kronecker_mul, det_kronecker,
    norm_mul, norm_pow, norm_pow, ← rdet_sq, ← rdet_sq,
    mul_pow _ _ 2, pow_right_comm A.rdet, pow_right_comm B.rdet]

@[simp] theorem rdet_smul (a : ℂ) (A : Matrix m n ℂ) :
    (a • A).rdet = ‖a‖ ^ Fintype.card m * A.rdet := by
  simpa [rdet_square, det_smul] using rdet_mul (a • 1) A

end

end OAI.NumberTheory.BirchSwinnertonDyer.Matrix
