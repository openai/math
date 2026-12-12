module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Rectangular Hilbert operator norm

Additional operations (tensor, blocks, projections).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open WithLp
open Matrix

namespace OAI.Analysis.MatrixNorm

variable {K m n p q : Type*} [RCLike K]
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

variable [DecidableEq n] [DecidableEq q]

lemma l2_opNorm_le_iff {A : Matrix m n K} {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ x, ‖toLp 2 (A *ᵥ x)‖ ≤ r * ‖toLp 2 x‖ := by
  refine ⟨fun h x => (l2_opNorm_mulVec A (toLp 2 x)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun h => ?_⟩
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun x => h x.ofLp

lemma l2_opNorm_le_iff_sq {A : Matrix m n K} {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ x, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ r ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  rw [l2_opNorm_le_iff hr]
  apply forall_congr'
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]

lemma l2_opNorm_one_le : ‖(1 : Matrix n n K)‖ ≤ 1 :=
  (l2_opNorm_le_iff zero_le_one).mpr <| by simp

lemma l2_opNorm_rows_le {f : p → m} (hf : Function.Injective f) (A : Matrix m n K) :
    ‖A.submatrix f id‖ ≤ ‖A‖ := by
  refine (l2_opNorm_le_iff_sq (norm_nonneg A)).mpr fun x => LE.le.trans ?_
    ((l2_opNorm_le_iff_sq (norm_nonneg A)).mp le_rfl x)
  classical
  exact (Finset.sum_image (f := fun i => ‖(A *ᵥ x) i‖ ^ 2) hf.injOn).symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)

lemma l2_opNorm_cols_le {f : q → n} (hf : Function.Injective f) (A : Matrix m n K) :
    ‖A.submatrix id f‖ ≤ ‖A‖ := by
  classical
  rw [← l2_opNorm_conjTranspose A, ← l2_opNorm_conjTranspose (A.submatrix _ _),
    conjTranspose_submatrix]
  exact l2_opNorm_rows_le hf Aᴴ

lemma l2_opNorm_submatrix_le {f : p → m} {g : q → n}
    (hf : Function.Injective f) (hg : Function.Injective g) (A : Matrix m n K) :
    ‖A.submatrix f g‖ ≤ ‖A‖ :=
  (l2_opNorm_rows_le hf (A.submatrix id g)).trans (l2_opNorm_cols_le hg A)

lemma l2_opNorm_submatrix_equiv (e : p ≃ m) (f : q ≃ n) (A : Matrix m n K) :
    ‖A.submatrix e f‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_submatrix_le e.injective f.injective A) ?_
  simpa using l2_opNorm_submatrix_le e.symm.injective f.symm.injective (A.submatrix e f)

lemma l2_opNorm_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) :
    ‖reindex e f A‖ = ‖A‖ :=
  l2_opNorm_submatrix_equiv e.symm f.symm A

lemma l2_opNorm_blockDiagonal' {ι : Type*} {a b : ι → Type*}
    [Fintype ι] [∀ i, Fintype (a i)] [∀ i, Fintype (b i)]
    [DecidableEq ι] [∀ i, DecidableEq (b i)]
    (M : (i : ι) → Matrix (a i) (b i) K) :
    ‖blockDiagonal' M‖ = ‖M‖ := by
  refine le_antisymm ((l2_opNorm_le_iff_sq (norm_nonneg _)).mpr fun x => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  · rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    let y : b i → K := fun k => x ⟨i,k⟩
    have eq (j) : (blockDiagonal' M *ᵥ x) ⟨i,j⟩ = (M i *ᵥ y) j := by
      simp only [mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro k _ h
        simp [blockDiagonal'_apply_ne _ _ _ h.symm]
      · simp
    simp_rw [eq]
    exact (l2_opNorm_le_iff_sq (norm_nonneg M)).mp (norm_le_pi_norm M i) y
  · have : M i = (blockDiagonal' M).submatrix (Sigma.mk i) (Sigma.mk i) := by ext; simp
    rw [this]
    exact l2_opNorm_submatrix_le (sigma_mk_injective) (sigma_mk_injective) _

lemma l2_opNorm_blockDiagonal (M : q → Matrix m n K) :
    ‖blockDiagonal M‖ = ‖M‖ := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (l2_opNorm_submatrix_equiv
    ((Equiv.prodComm m q).trans (Equiv.sigmaEquivProd q m).symm)
    ((Equiv.prodComm n q).trans (Equiv.sigmaEquivProd q n).symm)
    _).trans (l2_opNorm_blockDiagonal' M)

lemma l2_opNorm_kronecker_le (A : Matrix m n K) (B : Matrix p q K) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  rw [← show (A ⊗ₖ (1 : Matrix p p K)) * ((1 : Matrix n n K) ⊗ₖ B) = A ⊗ₖ B from
    (mul_kronecker_mul ..).symm.trans (by rw [Matrix.mul_one,Matrix.one_mul])]
  refine (l2_opNorm_mul ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · rw [kronecker_one, l2_opNorm_blockDiagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  · rw [one_kronecker, l2_opNorm_reindex, l2_opNorm_blockDiagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl

lemma l2_opNorm_mul_le {A : Matrix m n K} {c d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, ‖toLp 2 (A *ᵥ x)‖ * c ≤ d * ‖toLp 2 x‖) : ‖A‖ * c ≤ d := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hc).trans hd
  refine (le_div_iff₀ hc).mp ((l2_opNorm_le_iff (by positivity)).mpr ?_)
  intro x
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (h x)

lemma norm_entry_le_l2_opNorm (A : Matrix m n K) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  refine (PiLp.norm_apply_le (toLp 2 (A.col j)) i).trans ?_
  have := (l2_opNorm_le_iff (norm_nonneg A)).mp le_rfl (Pi.single j 1)
  rw [mulVec_single_one] at this
  simpa using this

lemma l2_opNorm_single [DecidableEq m] (i : m) (j : n) (c : K) :
    ‖single i j c‖ = ‖c‖ := by
  refine le_antisymm ((l2_opNorm_le_iff (norm_nonneg _)).mpr fun x => ?_) ?_
  · rw [single_mulVec]
    change ‖(PiLp.single 2 i (c * x j) : EuclideanSpace K m)‖ ≤ _
    simpa using mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (toLp 2 x) j) (norm_nonneg c)
  · simpa using norm_entry_le_l2_opNorm (single i j c) i j

lemma l2_opNorm_le_sum_norm (A : Matrix m n K) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  classical
  conv_lhs => rw [matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => (l2_opNorm_single ..).le

lemma l2_opNorm_le_of_entry (A : Matrix m n K) {C : ℝ} (h : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Fintype.card m * Fintype.card n * C := by
  simpa [mul_assoc] using (l2_opNorm_le_sum_norm A).trans <|
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

lemma l2_opNorm_fromRows (A : Matrix m n K) (B : Matrix p n K) :
    ‖fromRows A B‖ ≤ ‖A‖ + ‖B‖ := by
  refine (l2_opNorm_le_iff_sq (by positivity)).mpr fun x => ?_
  rw [fromRows_mulVec, Fintype.sum_sum_type]
  refine (add_le_add
    ((l2_opNorm_le_iff_sq (norm_nonneg A)).mp le_rfl x)
    ((l2_opNorm_le_iff_sq (norm_nonneg B)).mp le_rfl x)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg A,norm_nonneg B])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma l2_opNorm_fromCols (A : Matrix m n K) (B : Matrix m q K) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  classical
  rw [← l2_opNorm_conjTranspose _, ← l2_opNorm_conjTranspose A, ← l2_opNorm_conjTranspose B,
    conjTranspose_fromCols_eq_fromRows_conjTranspose]
  exact l2_opNorm_fromRows ..

lemma l2_opNorm_fromBlocks (A : Matrix m n K) (B : Matrix m q K) (C : Matrix p n K)
    (D : Matrix p q K) :
    ‖fromBlocks A B C D‖ ≤ (‖A‖ + ‖B‖) + (‖C‖ + ‖D‖) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (l2_opNorm_fromRows ..).trans
    (add_le_add (l2_opNorm_fromCols ..) (l2_opNorm_fromCols ..))

end OAI.Analysis.MatrixNorm

namespace Matrix

export OAI.Analysis.MatrixNorm
  (l2_opNorm_le_iff l2_opNorm_le_iff_sq l2_opNorm_one_le l2_opNorm_rows_le l2_opNorm_cols_le
    l2_opNorm_submatrix_le l2_opNorm_submatrix_equiv l2_opNorm_reindex l2_opNorm_blockDiagonal'
    l2_opNorm_blockDiagonal l2_opNorm_kronecker_le l2_opNorm_mul_le norm_entry_le_l2_opNorm
    l2_opNorm_single l2_opNorm_le_sum_norm l2_opNorm_le_of_entry l2_opNorm_fromRows
    l2_opNorm_fromCols l2_opNorm_fromBlocks)

end Matrix
