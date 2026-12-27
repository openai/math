module

public import OAI.NumberTheory.BirchSwinnertonDyer.Constructions
import Mathlib.Analysis.Matrix.PosDef

/-! SVD for wide matrices and unitary extensions on finite complex matrix spaces. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.Matrix

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.Matrix

variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l] [DecidableEq m]

section
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private theorem factor_through_unitary [FiniteDimensional ℂ E] (A B : E →ₗ[ℂ] F)
    (he : LinearMap.adjoint A ∘ₗ A = LinearMap.adjoint B ∘ₗ B) :
    ∃ U : F →ₗ[ℂ] F,
      LinearMap.adjoint U ∘ₗ U = LinearMap.id ∧
      U ∘ₗ A = B := by
  have hn (x) : ‖A x‖ = ‖B x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h : inner ℂ (A x) (A x) = inner ℂ (B x) (B x) := by
      rw [← A.adjoint_inner_left, ← B.adjoint_inner_left,
        ← LinearMap.comp_apply, he, LinearMap.comp_apply]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hs' (y : A.range) : A (s y) = y :=
    congrArg (fun a => ((a : A.range →ₗ[ℂ] A.range) y : F)) hs
  let v : A.range →ₗᵢ[ℂ] F := ⟨B ∘ₗ s, fun y => by rw [LinearMap.comp_apply, ← hn, hs']; rfl⟩
  let U := v.extend
  refine ⟨U.toLinearMap, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    exact U.inner_map_map x y
  apply LinearMap.ext
  intro x
  change v.extend (A.rangeRestrict x) = B x
  rw [LinearIsometry.extend_apply]
  change B (s _) = B x
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← hn,
    map_sub, hs']
  show ‖A x - A x‖ = 0
  rw [sub_self, norm_zero]
end

open BSD.Ad

omit [DecidableEq m] in
/-- Equal column Gram matrices imply unitary related. -/
theorem unitary_mul_of_gram [DecidableEq n] {A B : Matrix n m ℂ}
    (he : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * A = B := by
  classical
  have g := congrArg (toLpLin 2 2) he
  rw [toLpLin_mul 2 2 2, toLpLin_mul 2 2 2, show toLpLin 2 2 Aᴴ = _ from
      toEuclideanLin_conjTranspose_eq_adjoint A, show toLpLin 2 2 Bᴴ = _ from
      toEuclideanLin_conjTranspose_eq_adjoint B] at g
  obtain ⟨v, h, h'⟩ := factor_through_unitary (toLpLin 2 2 A) (toLpLin 2 2 B) g
  obtain ⟨U, rfl⟩ := (toLpLin 2 2).surjective v
  refine ⟨U, (toLpLin 2 2).injective ?_, (toLpLin 2 2).injective ?_⟩
  · rw [toLpLin_mul 2 2 2, toLpLin_one, show toLpLin 2 2 Uᴴ =
        LinearMap.adjoint (toLpLin 2 2 U) from toEuclideanLin_conjTranspose_eq_adjoint U]
    exact h
  · rw [toLpLin_mul 2 2 2]
    exact h'

omit [DecidableEq m] in
theorem mul_unitary_of_gram [DecidableEq n] {A B : Matrix m n ℂ}
    (he : A * Aᴴ = B * Bᴴ) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧ A * U = B := by
  obtain ⟨V,h,h'⟩ := unitary_mul_of_gram (A := Aᴴ) (B := Bᴴ) (by simpa)
  refine ⟨Vᴴ, by simpa using h, ?_⟩
  simpa using congrArg conjTranspose h'

omit [Fintype m] [Fintype l] in
theorem coiso_submatrix [DecidableEq l] {A : Matrix m n ℂ} (hA : A * Aᴴ = 1)
    {f : l → m} (hf : Function.Injective f) :
    A.submatrix f id * (A.submatrix f id)ᴴ = 1 := by
  calc
    _ = (A * Aᴴ).submatrix f f := rfl
    _ = 1 := by rw [hA, submatrix_one _ hf]

theorem extend_rows_of_coiso [DecidableEq n] {A : Matrix m n ℂ}
    (hA : A * Aᴴ = 1) {f : m → n} (hf : Function.Injective f) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧ U.submatrix f id = A := by
  let R := (1 : Matrix n n ℂ).submatrix f id
  have e (U : Matrix n n ℂ) : R * U = U.submatrix f id :=
    congrArg (·.submatrix f id) (Matrix.one_mul U)
  have hR : R * Rᴴ = 1 :=
    coiso_submatrix (A := (1 : Matrix n n ℂ)) (by simp) hf
  obtain ⟨U,h,h'⟩ := mul_unitary_of_gram (hR.trans hA.symm)
  exact ⟨U,h,(e U).symm.trans h'⟩

theorem rdet_pos_iff_det (A : Matrix m n ℂ) :
    0 < A.rdet ↔ IsUnit (A * Aᴴ).det := by
  simp [rdet]

open scoped ComplexOrder in
theorem rdet_pos_iff (A : Matrix m n ℂ) :
    0 < A.rdet ↔ ∃ B : Matrix n m ℂ, A * B = 1 := by
  rw [rdet_pos_iff_det]
  constructor
  · intro h
    exact ⟨Aᴴ * (A * Aᴴ)⁻¹, by rw [← Matrix.mul_assoc, mul_nonsing_inv _ h]⟩
  rintro ⟨B,hB⟩
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y h
  have h' : (A * Aᴴ) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    exact h
  rw [self_mul_conjTranspose_mulVec_eq_zero] at h'
  apply sub_eq_zero.mp
  calc
    x - y = (A * B)ᴴ *ᵥ (x - y) := by rw [hB, conjTranspose_one, one_mulVec]
    _ = 0 := by rw [conjTranspose_mul, ← mulVec_mulVec, h', mulVec_zero]

theorem card_le_of_rdet_pos {A : Matrix m n ℂ} (h : 0 < A.rdet) :
    Fintype.card m ≤ Fintype.card n := by
  obtain ⟨B,hB⟩ := (rdet_pos_iff _).mp h
  simpa [hB] using (rank_mul_le_left A B).trans A.rank_le_card_width

open scoped ComplexOrder in
private theorem rowGramFactor (A : Matrix m n ℂ) :
    ∃ (U : Matrix m m ℂ) (s : m → ℝ), Uᴴ * U = 1 ∧
      (∀ i, 0 ≤ s i) ∧
      let P := U * diagonal (fun i => (s i : ℂ))
      A * Aᴴ = P * Pᴴ := by
  have h := posSemidef_self_mul_conjTranspose A
  let U : Matrix m m ℂ := h.1.eigenvectorUnitary
  let e := h.1.eigenvalues
  have he (i) : 0 ≤ e i := h.eigenvalues_nonneg i
  have eq : A * Aᴴ = U * diagonal (fun i => (e i : ℂ)) * Uᴴ := h.1.spectral_theorem
  let D := diagonal (fun i => (√(e i) : ℂ))
  have hD : D * Dᴴ = diagonal (fun i => (e i : ℂ)) := by
    unfold D
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    apply congrArg
    funext i
    simp [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (he i)]
  refine ⟨U,_,h.1.eigenvectorUnitary.property.1,
    fun i => Real.sqrt_nonneg (e i),?_⟩
  show A * Aᴴ = (U * D) * (U * D)ᴴ
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, hD,
    ← Matrix.mul_assoc]
  exact eq

/-- Short-form singular value decomposition U Diag(s) V,
when input dimension ≥ output dimension. V co-isometry.
No ordering of singular values specified. -/
structure RowSVD (A : Matrix m n ℂ) where
  U : Matrix m m ℂ
  s : m → ℝ
  V : Matrix m n ℂ
  iso : Uᴴ * U = 1
  nonneg (i : m) : 0 ≤ s i
  coiso : V * Vᴴ = 1
  eqn : U * diagonal (fun i => (s i : ℂ)) * V = A

theorem exists_rowSVD (A : Matrix m n ℂ) (h : Fintype.card m ≤ Fintype.card n) :
    Nonempty (RowSVD A) := by
  classical
  obtain ⟨U,s,hu,hs,e⟩ := rowGramFactor A
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  let R := (1 : Matrix n n ℂ).submatrix f id
  have hR : R * Rᴴ = 1 :=
    coiso_submatrix (A := (1 : Matrix n n ℂ)) (by simp) f.injective
  let P := U * diagonal (fun i => (s i : ℂ))
  have he : P * R * (P * R)ᴴ = A * Aᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hR, Matrix.one_mul]
    exact Eq.symm e
  obtain ⟨W,hW,h⟩ := mul_unitary_of_gram he
  refine ⟨⟨U,s,R * W,hu,hs,?_,?_⟩⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W,
      hW, Matrix.one_mul, hR]
  · rw [← Matrix.mul_assoc _ R]
    exact h

theorem exists_rowSVD_of_rdet_pos {A : Matrix m n ℂ} (h : 0 < A.rdet) :
    Nonempty (RowSVD A) := exists_rowSVD _ (card_le_of_rdet_pos h)

namespace RowSVD

variable {A : Matrix m n ℂ} (S : RowSVD A)

@[simp]
theorem unitary : S.U ∈ unitaryGroup m ℂ := mem_unitaryGroup_iff'.mpr S.iso

theorem rdet_eq : A.rdet = ∏ i, S.s i := by
  conv_lhs => rw [← S.eqn]
  rw [rdet_mul_of_coiso _ S.coiso, rdet_mul,
    rdet_of_coiso S.unitary.2, one_mul, rdet_diagonal]
  simp [abs_of_nonneg, S.nonneg]

theorem opNorm_eq : A.opNorm = ‖S.s‖ := by
  conv_lhs => rw [← S.eqn]
  rw [opNorm_mul_of_coiso _ S.coiso, opNorm_mul_of_iso S.iso, opNorm_diagonal]
  apply le_antisymm <;> rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)] <;> intro i
  · simpa using norm_le_pi_norm S.s i
  · simpa using norm_le_pi_norm (fun i => (S.s i : ℂ)) i

theorem opNorm_le_iff {r : ℝ} (hr : 0 ≤ r) :
    A.opNorm ≤ r ↔ ∀ i, S.s i ≤ r := by
  rw [S.opNorm_eq, pi_norm_le_iff_of_nonneg hr]
  simp [abs_of_nonneg, S.nonneg]

theorem le_opNorm (i) : S.s i ≤ A.opNorm :=
  (S.opNorm_le_iff A.opNorm_nonneg).mp le_rfl i

theorem pos (h : 0 < A.rdet) (i) : 0 < S.s i := by
  apply lt_of_le_of_ne' (S.nonneg i)
  rw [S.rdet_eq] at h
  exact Finset.prod_ne_zero_iff.mp h.ne' i (Finset.mem_univ _)

end RowSVD

theorem rdet_le (A : Matrix m n ℂ) :
    A.rdet ≤ A.opNorm ^ Fintype.card m := by
  rcases le_or_gt A.rdet 0 with h | h
  · exact h.trans (pow_nonneg A.opNorm_nonneg _)
  obtain ⟨S⟩ := exists_rowSVD_of_rdet_pos h
  rw [S.rdet_eq]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => S.nonneg i) (fun i _ => S.le_opNorm i)

theorem rdet_mul_le (A : Matrix m n ℂ) (B : Matrix n l ℂ) :
    (A * B).rdet ≤ A.rdet * B.opNorm ^ Fintype.card m := by
  rcases le_or_gt (A * B).rdet 0 with h | h
  · exact h.trans (mul_nonneg A.rdet_nonneg (pow_nonneg B.opNorm_nonneg _))
  obtain ⟨C,hC⟩ := (rdet_pos_iff _).mp h
  rw [Matrix.mul_assoc] at hC
  obtain ⟨S⟩ := exists_rowSVD_of_rdet_pos ((rdet_pos_iff _).mpr ⟨_, hC⟩)
  conv_lhs => rw [← S.eqn]
  conv_rhs => rw [← S.eqn]
  rw [rdet_mul_of_coiso _ S.coiso, Matrix.mul_assoc, rdet_mul]
  apply mul_le_mul_of_nonneg_left _ (rdet_nonneg _)
  exact (rdet_le _).trans (pow_le_pow_left₀ (opNorm_nonneg _) ((opNorm_mul_le ..).trans
    (mul_le_of_le_one_left B.opNorm_nonneg (opNorm_le_one_of_coiso S.coiso))) _)

theorem norm_det_le_opNorm (A : Matrix m m ℂ) :
    ‖A.det‖ ≤ A.opNorm ^ Fintype.card m :=
  A.rdet_square.symm.trans_le A.rdet_le

end OAI.NumberTheory.BirchSwinnertonDyer.Matrix
