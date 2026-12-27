module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Hilbert and operator norms on arrays. Complex, finite.
Functions to avoid ambiguity of matrix normed-space instances
and avoid DecidableEq / Fintype parameters where possible.
`Matrix.opNorm` always L² operator norm. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped Matrix.Norms.L2Operator
open WithLp

variable {m n l : Type*}

namespace BSD.Ad

/-- Euclidean norm. -/
def l2 [Finite n] (x : n → ℂ) : ℝ :=
  letI := Fintype.ofFinite n
  ‖toLp 2 x‖

theorem l2_eq_norm [Fintype n] (x : n → ℂ) : l2 x = ‖toLp 2 x‖ := by
  unfold l2
  rw [Subsingleton.elim (Fintype.ofFinite n) (inferInstance : Fintype n)]

theorem l2_sq [Fintype n] (x : n → ℂ) : l2 x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [l2_eq_norm, EuclideanSpace.norm_sq_eq]

section
variable [Finite n]

theorem l2_nonneg (x : n → ℂ) : 0 ≤ l2 x := by
  let := Fintype.ofFinite n
  rw [l2_eq_norm]; exact norm_nonneg _

@[simp]
theorem l2_eq_zero {x : n → ℂ} : l2 x = 0 ↔ x = 0 := by
  let := Fintype.ofFinite n
  simp [l2_eq_norm]

theorem l2_pos {x : n → ℂ} : 0 < l2 x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (l2_nonneg x), ne_comm, Ne, l2_eq_zero]

@[simp]
theorem l2_zero : l2 (0 : n → ℂ) = 0 := l2_eq_zero.mpr rfl

@[fun_prop]
theorem continuous_l2 : Continuous (l2 : (n → ℂ) → ℝ) := by
  let := Fintype.ofFinite n
  simp_rw [show (@l2 n _) = fun x => ‖toLp 2 x‖ by exact funext l2_eq_norm]
  fun_prop

theorem l2_add_le (x y : n → ℂ) : l2 (x + y) ≤ l2 x + l2 y := by
  let := Fintype.ofFinite n
  simp_rw [l2_eq_norm, toLp_add]
  exact norm_add_le ..

@[simp]
theorem l2_smul (a : ℂ) (x : n → ℂ) : l2 (a • x) = ‖a‖ * l2 x := by
  let := Fintype.ofFinite n
  simp only [l2_eq_norm, toLp_smul, norm_smul]

@[simp]
theorem l2_neg (x : n → ℂ) : l2 (-x) = l2 x := by
  simpa using l2_smul (-1) x

theorem l2_apply_le (x : n → ℂ) (i : n) : ‖x i‖ ≤ l2 x := by
  let := Fintype.ofFinite n
  rw [← sq_le_sq₀ (norm_nonneg _) (l2_nonneg _), l2_sq]
  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

@[simp]
theorem l2_single [DecidableEq n] (i : n) (a : ℂ) :
    l2 (Pi.single i a : n → ℂ) = ‖a‖ := by
  let := Fintype.ofFinite n
  rw [← sq_eq_sq₀ (l2_nonneg _) (norm_nonneg _), l2_sq]
  simp [Pi.single_apply, apply_ite]

theorem l2_equiv [Finite m] (e : m ≃ n) (x : n → ℂ) :
    l2 (fun i => x (e i)) = l2 x := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  rw [← sq_eq_sq₀ (l2_nonneg _) (l2_nonneg _), l2_sq, l2_sq]
  exact e.sum_comp (fun i => ‖x i‖ ^ 2)

theorem l2_mono {x y : n → ℂ} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : l2 x ≤ l2 y := by
  let := Fintype.ofFinite n
  rw [← sq_le_sq₀ (l2_nonneg _) (l2_nonneg _), l2_sq, l2_sq]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _

theorem l2_congr {x y : n → ℂ} (h : ∀ i, ‖x i‖ = ‖y i‖) : l2 x = l2 y :=
  le_antisymm (l2_mono fun i => (h i).le) (l2_mono fun i => (h i).ge)

@[simp]
theorem l2_star (x : n → ℂ) : l2 (star x) = l2 x := l2_congr (by simp)

theorem l2_const (a : ℂ) : l2 (fun _ : n => a) = √(Nat.card n) * ‖a‖ := by
  let := Fintype.ofFinite n
  rw [← sq_eq_sq₀ (l2_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity), l2_sq]
  simp [Nat.card_eq_fintype_card]

theorem l2_comp_injective [Finite m] {f : m → n} (h : Function.Injective f) (x : n → ℂ) :
    l2 (fun i => x (f i)) ≤ l2 x := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  rw [← sq_le_sq₀ (l2_nonneg _) (l2_nonneg _), l2_sq, l2_sq]
  simpa using Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ‖x i‖ ^ 2)
    (Finset.subset_univ (Finset.univ.map ⟨f, h⟩)) (fun _ _ _ => sq_nonneg _)

theorem l2_prod [Finite m] (x : m → ℂ) (y : n → ℂ) :
    l2 (fun z : m × n => x z.1 * y z.2) = l2 x * l2 y := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  rw [← sq_eq_sq₀ (l2_nonneg _) (mul_nonneg (l2_nonneg _) (l2_nonneg _)),
    mul_pow, l2_sq, l2_sq, l2_sq]
  simp [Fintype.sum_prod_type, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]

end

theorem norm_dotProduct_le [Fintype n] (x y : n → ℂ) :
    ‖x ⬝ᵥ y‖ ≤ l2 x * l2 y := by
  apply (norm_sum_le ..).trans
  simp only [norm_mul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
  rw [← l2_sq, ← l2_sq, Real.sqrt_sq (l2_nonneg _), Real.sqrt_sq (l2_nonneg _)]

end BSD.Ad

namespace Matrix
open _root_.Matrix

open BSD.Ad

open Classical in
/-- Operator norm with Euclidean structures. -/
def opNorm [Finite m] [Finite n] (A : Matrix m n ℂ) : ℝ :=
  letI := Fintype.ofFinite m
  letI := Fintype.ofFinite n
  ‖A‖

theorem opNorm_eq_norm [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : A.opNorm = ‖A‖ := by
  unfold opNorm
  rw [Subsingleton.elim (Fintype.ofFinite m) (inferInstance : Fintype m),
    Subsingleton.elim (Fintype.ofFinite n) (inferInstance : Fintype n)]

theorem opNorm_le_iff [Finite m] [Fintype n] (A : Matrix m n ℂ) {r : ℝ} (hr : 0 ≤ r) :
    A.opNorm ≤ r ↔ ∀ x, l2 (A *ᵥ x) ≤ r * l2 x := by
  classical
  let := Fintype.ofFinite m
  rw [opNorm_eq_norm, l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hr]
  simp_rw [l2_eq_norm]
  exact (WithLp.equiv 2 (n → ℂ)).forall_congr_left

section
variable [Finite m] [Finite n]

@[fun_prop]
theorem continuous_opNorm : Continuous (opNorm : Matrix m n ℂ → ℝ) := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  rw [funext opNorm_eq_norm]; exact continuous_norm

theorem opNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ A.opNorm := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  rw [opNorm_eq_norm]; exact norm_nonneg _

@[simp]
theorem opNorm_eq_zero {A : Matrix m n ℂ} : A.opNorm = 0 ↔ A = 0 := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  rw [opNorm_eq_norm, norm_eq_zero]

@[simp]
theorem opNorm_zero : opNorm (0 : Matrix m n ℂ) = 0 := opNorm_eq_zero.mpr rfl

theorem opNorm_pos {A : Matrix m n ℂ} : 0 < A.opNorm ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right A.opNorm_nonneg, ne_comm, Ne, opNorm_eq_zero]

theorem opNorm_add_le (A B : Matrix m n ℂ) : (A + B).opNorm ≤ A.opNorm + B.opNorm := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  simp_rw [opNorm_eq_norm]; exact norm_add_le ..

theorem opNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) :
    (∑ i ∈ s, f i).opNorm ≤ ∑ i ∈ s, (f i).opNorm := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  simp_rw [opNorm_eq_norm]; exact norm_sum_le ..

@[simp]
theorem opNorm_smul (a : ℂ) (A : Matrix m n ℂ) :
    (a • A).opNorm = ‖a‖ * A.opNorm := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  simp_rw [opNorm_eq_norm]; exact norm_smul ..

@[simp]
theorem opNorm_neg (A : Matrix m n ℂ) : (-A).opNorm = A.opNorm := by
  simpa using opNorm_smul (-1) A

theorem opNorm_sub_le (A B : Matrix m n ℂ) : (A - B).opNorm ≤ A.opNorm + B.opNorm := by
  simpa [sub_eq_add_neg] using A.opNorm_add_le (-B)

@[simp]
theorem opNorm_conjTranspose (A : Matrix m n ℂ) : Aᴴ.opNorm = A.opNorm := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  simp_rw [opNorm_eq_norm]; exact l2_opNorm_conjTranspose _

end

theorem l2_mulVec_le [Finite m] [Fintype n] (A : Matrix m n ℂ) (x : n → ℂ) :
    l2 (A *ᵥ x) ≤ A.opNorm * l2 x :=
  (A.opNorm_le_iff A.opNorm_nonneg).mp le_rfl x

theorem l2_vecMul_le [Fintype m] [Finite n] (A : Matrix m n ℂ) (x : m → ℂ) :
    l2 (x ᵥ* A) ≤ A.opNorm * l2 x := by
  rw [← l2_star (x ᵥ* A), star_vecMul]
  simpa using Aᴴ.l2_mulVec_le (star x)

private theorem opNorm_transpose_le [Finite m] [Finite n] (A : Matrix m n ℂ) :
    Aᵀ.opNorm ≤ A.opNorm := by
  let := Fintype.ofFinite m
  rw [opNorm_le_iff _ A.opNorm_nonneg]
  simpa only [mulVec_transpose] using A.l2_vecMul_le

section
variable [Finite m] [Finite n]

@[simp]
theorem opNorm_transpose (A : Matrix m n ℂ) : Aᵀ.opNorm = A.opNorm :=
  le_antisymm A.opNorm_transpose_le Aᵀ.opNorm_transpose_le

open ComplexConjugate in
@[simp]
theorem opNorm_map_conj (A : Matrix m n ℂ) : (A.map conj).opNorm = A.opNorm :=
  Aᴴ.opNorm_transpose.trans A.opNorm_conjTranspose

theorem l2_col_le_opNorm (A : Matrix m n ℂ) (j : n) : l2 (A.col j) ≤ A.opNorm := by
  classical
  let := Fintype.ofFinite n
  simpa [Matrix.mulVec_single] using A.l2_mulVec_le (Pi.single j 1)

theorem l2_row_le_opNorm (A : Matrix m n ℂ) (i : m) : l2 (A i) ≤ A.opNorm :=
  (Aᵀ.l2_col_le_opNorm i).trans_eq A.opNorm_transpose

theorem norm_apply_le_opNorm (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ A.opNorm :=
  (l2_apply_le ..).trans (A.l2_row_le_opNorm i)

theorem opNorm_mul_le [Fintype l] (A : Matrix m l ℂ) (B : Matrix l n ℂ) :
    (A * B).opNorm ≤ A.opNorm * B.opNorm := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  simp_rw [opNorm_eq_norm]; exact l2_opNorm_mul ..

theorem opNorm_one_le [DecidableEq n] :
    opNorm (1 : Matrix n n ℂ) ≤ 1 := by
  let := Fintype.ofFinite n
  simp [opNorm_le_iff _ zero_le_one]

@[simp]
theorem opNorm_one [DecidableEq n] [Nonempty n] :
    opNorm (1 : Matrix n n ℂ) = 1 := by
  apply le_antisymm opNorm_one_le
  let i : n := Classical.ofNonempty
  simpa using (1 : Matrix n n ℂ).norm_apply_le_opNorm i i

/-- Hilbert-Schmidt norm. -/
@[expose] def hsNorm (A : Matrix m n ℂ) : ℝ :=
  l2 (fun x : m × n => A x.1 x.2)

theorem hsNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ A.hsNorm := l2_nonneg _

@[simp]
theorem hsNorm_transpose (A : Matrix m n ℂ) : Aᵀ.hsNorm = A.hsNorm :=
  l2_equiv (Equiv.prodComm ..) (fun x : m × n => A x.1 x.2)

@[simp]
theorem hsNorm_zero : hsNorm (0 : Matrix m n ℂ) = 0 := l2_zero

end

theorem hsNorm_sq_row [Fintype m] [Finite n] (A : Matrix m n ℂ) :
    A.hsNorm ^ 2 = ∑ i, l2 (A i) ^ 2 := by
  let := Fintype.ofFinite n
  simp [hsNorm, l2_sq, Fintype.sum_prod_type]

theorem hsNorm_sq_col [Finite m] [Fintype n] (A : Matrix m n ℂ) :
    A.hsNorm ^ 2 = ∑ j, l2 (A.col j) ^ 2 := by
  rw [← hsNorm_transpose]
  exact Aᵀ.hsNorm_sq_row

theorem hsNorm_le_row [Finite m] [Finite n] (A : Matrix m n ℂ) :
    A.hsNorm ≤ √(Nat.card m) * A.opNorm := by
  let := Fintype.ofFinite m
  rw [← sq_le_sq₀ A.hsNorm_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) A.opNorm_nonneg),
    hsNorm_sq_row, mul_pow, Real.sq_sqrt (by positivity)]
  have : (∑ i, l2 (A i) ^ 2) ≤ ∑ _i : m, A.opNorm ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (l2_nonneg _) (A.l2_row_le_opNorm i) _
  simpa [Nat.card_eq_fintype_card] using this

theorem hsNorm_le_col [Finite m] [Finite n] (A : Matrix m n ℂ) :
    A.hsNorm ≤ √(Nat.card n) * A.opNorm := by
  simpa using Aᵀ.hsNorm_le_row

theorem opNorm_le_hsNorm [Finite m] [Finite n] (A : Matrix m n ℂ) :
    A.opNorm ≤ A.hsNorm := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  rw [opNorm_le_iff _ A.hsNorm_nonneg]
  intro x
  rw [← sq_le_sq₀ (l2_nonneg _)
      (mul_nonneg A.hsNorm_nonneg (l2_nonneg _)),
    l2_sq, mul_pow, hsNorm_sq_row, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_dotProduct_le _ _) _

theorem hsNorm_mul_le_left [Finite m] [Finite n] [Fintype l]
    (A : Matrix m l ℂ) (B : Matrix l n ℂ) :
    (A * B).hsNorm ≤ A.opNorm * B.hsNorm := by
  let := Fintype.ofFinite n
  rw [← sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg A.opNorm_nonneg B.hsNorm_nonneg),
    mul_pow, hsNorm_sq_col, hsNorm_sq_col, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (l2_nonneg _) (A.l2_mulVec_le (B.col j)) _

theorem hsNorm_mul_le_right [Finite m] [Finite n] [Fintype l]
    (A : Matrix m l ℂ) (B : Matrix l n ℂ) :
    (A * B).hsNorm ≤ A.hsNorm * B.opNorm := by
  rw [← hsNorm_transpose (A * B), transpose_mul, mul_comm]
  simpa using Bᵀ.hsNorm_mul_le_left Aᵀ

theorem opNorm_diagonal [Fintype n] [DecidableEq n] (x : n → ℂ) :
    (diagonal x).opNorm = ‖x‖ := by
  rw [opNorm_eq_norm]
  exact l2_opNorm_diagonal x

theorem opNorm_diagonal_le [Finite n] [DecidableEq n] (x : n → ℂ)
    {r : ℝ} (hr : 0 ≤ r) :
    (diagonal x).opNorm ≤ r ↔ ∀ i, ‖x i‖ ≤ r := by
  let := Fintype.ofFinite n
  rw [opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg hr

/-- Row volume. Agrees with absolute determinant for square matrices;
nonzero iff full row rank. -/
@[expose] def rdet [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) : ℝ :=
  √‖(A * Aᴴ).det‖

end Matrix

end OAI.NumberTheory.BirchSwinnertonDyer
