module

public import Mathlib.Analysis.Matrix.Spectrum

/-! Masks: press a spectral matrix against an orthogonal projector,
represented here by a list of orthonormal vectors.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel

open Matrix
open scoped ComplexConjugate InnerProductSpace

abbrev Mat (ι : Type) := Matrix ι ι ℂ

structure Mask (ι : Type) [Fintype ι] where
  dim : ℕ
  row : Fin dim → EuclideanSpace ℂ ι
  orth : Orthonormal ℂ row

variable {ι : Type} [Fintype ι]

namespace Mask
variable (P : Mask ι)

theorem dim_le : P.dim ≤ Fintype.card ι := by
  simpa only [Fintype.card_fin, finrank_euclideanSpace] using
    P.orth.linearIndependent.fintype_card_le_finrank

def kills (v : ι → ℂ) : Prop :=
  ∀ k, ⟪P.row k, WithLp.toLp 2 v⟫_ℂ = 0

variable [DecidableEq ι]

def peek : Mat ι →ₗ[ℂ] ℂ where
  toFun A := ∑ k, ⟪P.row k, toEuclideanLin A (P.row k)⟫_ℂ
  map_add' A B := by rw [map_add]; simp_rw [LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]
  map_smul' c A := by
    rw [map_smul, RingHom.id_apply]
    simp_rw [LinearMap.smul_apply, inner_smul_right, smul_eq_mul, Finset.mul_sum]

theorem peek_def (A : Mat ι) :
    P.peek A = ∑ k, ⟪P.row k, toEuclideanLin A (P.row k)⟫_ℂ := rfl

theorem peek_one : P.peek 1 = P.dim := by
  rw [peek_def]
  simp_rw [toLpLin_apply, one_mulVec, WithLp.toLp_ofLp,
    inner_self_eq_norm_sq_to_K, P.orth.norm_eq_one]
  simp

theorem norm_peek_one : ‖P.peek 1‖ ≤ Fintype.card ι := by
  rw [peek_one, Complex.norm_natCast]
  exact_mod_cast P.dim_le

theorem peek_conjTranspose (A : Mat ι) : P.peek Aᴴ = conj (P.peek A) := by
  simp_rw [peek_def, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    map_sum, inner_conj_symm]

theorem peek_rank {A : Mat ι} (v w : ι → ℂ) (h : ∀ i j, A i j = v i * w j) :
    P.peek A = ∑ k, conj ⟪P.row k, WithLp.toLp 2 (star w)⟫_ℂ * ⟪P.row k, WithLp.toLp 2 v⟫_ℂ := by
  rw [peek_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_conj_symm, ← inner_smul_right]
  congr 1
  apply PiLp.ext; intro i
  rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_star]
  simp only [toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, h, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rank_kill {A : Mat ι} (v w : ι → ℂ) (h : ∀ i j, A i j = v i * w j)
    (hk : P.kills v) : P.peek A = 0 := by
  rw [P.peek_rank v w h]
  exact Finset.sum_eq_zero fun k _ => by rw [hk k, mul_zero]

theorem rank_l2 {A : Mat ι} (v w : ι → ℂ) (h : ∀ i j, A i j = v i * w j) :
    ‖P.peek A‖ ≤ √(∑ i, ‖v i‖ ^ 2) * √(∑ i, ‖w i‖ ^ 2) := by
  rw [P.peek_rank v w h]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul, RCLike.norm_conj]
  rw [mul_comm]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  apply mul_le_mul (Real.sqrt_le_sqrt ((P.orth.sum_inner_products_le _).trans ?_))
    (Real.sqrt_le_sqrt ((P.orth.sum_inner_products_le _).trans ?_))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  all_goals rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

omit [DecidableEq ι] in
private theorem sumsq_bound {A : Mat ι} {e : ℝ} (he : ∀ i j, ‖A i j‖ ≤ e) :
    √(∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ Fintype.card ι * e := by
  cases isEmpty_or_nonempty ι
  · simp
  have he0 := (norm_nonneg _).trans (he (Classical.arbitrary _) (Classical.arbitrary _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (he i j) 2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem rank_bound {A : Mat ι} (v w : ι → ℂ) (h : ∀ i j, A i j = v i * w j)
    {e : ℝ} (he : ∀ i j, ‖A i j‖ ≤ e) : ‖P.peek A‖ ≤ Fintype.card ι * e := by
  refine (P.rank_l2 v w h).trans ?_
  rw [← Real.sqrt_mul (by positivity)]
  rw [Finset.sum_mul]
  simpa only [h, norm_mul, mul_pow, Finset.mul_sum] using sumsq_bound he

theorem peek_frobenius (A : Mat ι) :
    ‖P.peek A‖ ≤ √(Fintype.card ι) * √(∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  let rowM (i : ι) : Mat ι := Matrix.of fun k j => if k = i then A i j else 0
  have h : (∑ i, rowM i) = A := by ext; simp [rowM, Matrix.sum_apply]
  calc
    _ = ‖∑ i, P.peek (rowM i)‖ := by rw [← map_sum, h]
    _ ≤ ∑ i, 1 * √(∑ j, ‖A i j‖ ^ 2) :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
        refine (P.rank_l2 (fun k => if k = i then 1 else 0) (A i)
          (fun k j => by simp [rowM])).trans ?_
        simp [apply_ite (‖·‖), ite_pow]
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans <| by
      have g (i) : 0 ≤ ∑ j, ‖A i j‖ ^ 2 := by positivity
      simp [Real.sq_sqrt (g _)]

theorem peek_bound {A : Mat ι} {e : ℝ} (he : ∀ i j, ‖A i j‖ ≤ e) :
    ‖P.peek A‖ ≤ (Fintype.card ι : ℝ) ^ 2 * e := by
  refine (P.peek_frobenius A).trans ?_
  rw [sq, mul_assoc]
  refine mul_le_mul ?_ (sumsq_bound he) (Real.sqrt_nonneg _) (by positivity)
  cases isEmpty_or_nonempty ι
  · simp
  exact Real.sqrt_le_left (by positivity) |>.mpr
    (le_self_pow₀ (by exact_mod_cast Fintype.card_pos) (by decide))

omit [DecidableEq ι] in
private theorem exists_kills (S : Finset (EuclideanSpace ℂ ι)) :
    ∃ P : Mask ι, Fintype.card ι ≤ P.dim + S.card ∧ ∀ v ∈ S, P.kills v.ofLp := by
  let V := Submodule.span ℂ (↑S : Set (EuclideanSpace ℂ ι))
  let b := stdOrthonormalBasis ℂ Vᗮ
  let P : Mask ι := ⟨_, fun k => (b k).1, b.orthonormal⟩
  refine ⟨P, ?_, fun v hv k => ?_⟩
  · rw [← finrank_euclideanSpace (𝕜 := ℂ), ← V.finrank_add_finrank_orthogonal,
      add_comm P.dim]
    exact Nat.add_le_add (finrank_span_finset_le_card (R := ℂ) S) le_rfl
  · rw [WithLp.toLp_ofLp]
    exact (V.mem_orthogonal' _).mp (b k).2 v (Submodule.subset_span hv)

omit [DecidableEq ι] in
theorem exists_both {α β : Type*} (s : Finset α) (f : α → ι → ℂ) (t : Finset β)
    (g : β → ι → ℂ) :
    ∃ P : Mask ι, (∀ a ∈ s, P.kills (f a)) ∧ (∀ b ∈ t, P.kills (g b)) ∧
      Fintype.card ι ≤ P.dim + (s.card + t.card) := by
  classical
  let S : Finset (EuclideanSpace ℂ ι) := s.image fun a => WithLp.toLp 2 (f a)
  let T : Finset (EuclideanSpace ℂ ι) := t.image fun b => WithLp.toLp 2 (g b)
  obtain ⟨P, hd, hk⟩ := exists_kills (S ∪ T)
  refine ⟨P, fun a ha => ?_, fun b hb => ?_, hd.trans ?_⟩
  · exact hk (WithLp.toLp 2 (f a)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
  · exact hk (WithLp.toLp 2 (g b)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
  · exact Nat.add_le_add_left ((Finset.card_union_le S T).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _

/-- Test on an eigensubspace (the real `g` allows testing from either side). -/
theorem peek_ge_eigen {A : Mat ι} {α : Type} [Fintype α] (b : OrthonormalBasis α ℂ (EuclideanSpace ℂ ι))
    (w : α → ℝ) (eigen : ∀ i, toEuclideanLin A (b i) = (w i : ℂ) • b i)
    {c g : ℝ} (h : ∀ i, c ≤ g * w i ∨ P.kills (b i).ofLp) :
    P.dim * c ≤ g * (P.peek A).re := by
  rw [peek_def, Complex.re_sum, Finset.mul_sum]
  apply le_trans (b := ∑ _k : Fin P.dim, c)
  · simp
  apply Finset.sum_le_sum
  intro k _
  let x := P.row k
  have h1 : ⟪x, x⟫_ℂ = 1 := by simp [x, inner_self_eq_norm_sq_to_K, P.orth.norm_eq_one]
  change c ≤ g * (⟪x, toEuclideanLin A x⟫_ℂ).re
  nth_rw 2 [← b.sum_repr' x]
  rw [map_sum, inner_sum, Complex.re_sum, Finset.mul_sum]
  calc
    c = c * (∑ i, (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re) := by
      rw [← Complex.re_sum, b.sum_inner_mul_inner, h1]; simp
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, eigen, inner_smul_right, inner_smul_right, ← inner_conj_symm (b i) x]
      rcases h i with hi | hi
      · generalize ⟪x, b i⟫_ℂ = z
        rw [show conj z * (↑(w i) * z) = ↑(w i) * (z * conj z) by ring,
          Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hi (Complex.normSq_nonneg z)
      · have hz : ⟪x, b i⟫_ℂ = 0 := hi k
        simp [hz]

/-- Intersect an arbitrary high eigenspace with the orthogonal complement of the
listed columns. `g` allows either orientation. -/
theorem exists_high {A : Mat ι} (hA : A.IsHermitian)
    (s : Finset ι) {c g : ℝ} (hc : 0 ≤ c) (high : ∀ i ∈ s, c ≤ g * hA.eigenvalues i)
    {α : Type*} (K : Finset α) (f : α → ι → ℂ) :
    ∃ P : Mask ι, (∀ a ∈ K, P.kills (f a)) ∧
      (s.card - (K.card : ℝ)) * c ≤ g * (P.peek A).re := by
  obtain ⟨Q, hK, hs, hd⟩ :=
    exists_both K f sᶜ (fun i => (hA.eigenvectorBasis i).ofLp)
  refine ⟨Q, hK, ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hc)
    (Q.peek_ge_eigen hA.eigenvectorBasis hA.eigenvalues ?_ ?_)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show s.card ≤ Q.dim + K.card by
      have := Finset.card_add_card_compl s
      omega)
  · intro i
    rw [toLpLin_apply, hA.mulVec_eigenvectorBasis]
    apply PiLp.ext; intro j; simp
  · intro i
    by_cases hi : i ∈ s
    · exact .inl (high i hi)
    · exact .inr (hs i (Finset.mem_compl.mpr hi))

end Mask

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel
