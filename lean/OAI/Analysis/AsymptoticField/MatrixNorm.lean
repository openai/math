module

import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ultrametric matrix estimates

`Matrix.Norms.Elementwise` (sup over entries). No dimension factors in the
product estimates. The inverse estimate follows by Cramer's rule.
Also general matrix identities useful around unit determinant.
-/

namespace OAI.Analysis

public section
namespace AsymptoticField
open scoped Matrix Matrix.Norms.Elementwise

/-- The determinant estimate for an abstract ultrametric "price" predicate on
scalars. This is used for systems of estimates (e.g. jets) compatible with
finite summation at a common price, negation, and (multiplicative) products. -/
theorem det_price_rule {X K m : Type} [CommRing K] [Fintype m] [DecidableEq m]
    (P : (X → K) → ℝ → Prop)
    (one : P (fun _ => 1) 1)
    (mul : ∀ {f g a b}, P f a → P g b → P (fun x => f x * g x) (a * b))
    (neg : ∀ {f a}, P f a → P (fun x => -f x) a)
    (sum : ∀ {ι : Type} {s : Finset ι} {f : ι → X → K} {a}, 0 ≤ a →
      (∀ i ∈ s, P (f i) a) → P (fun x => ∑ i ∈ s, f i x) a)
    {A : X → Matrix m m K} {a} (ha : 0 ≤ a) (h : ∀ i j, P (fun x => A x i j) a) :
    P (fun x => (A x).det) (a ^ Fintype.card m) := by
  simp only [Matrix.det_apply]
  refine sum (pow_nonneg ha _) fun σ _ => ?_
  have hp (t : Finset m) : P (fun y => ∏ i ∈ t, A y (σ i) i) (a ^ t.card) := by
    induction t using Finset.induction_on with
    | empty => simpa using one
    | @insert i t hi ih =>
      simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact mul (h _ _) ih
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · simpa [e] using hp Finset.univ
  · simpa [e] using neg (hp Finset.univ)

section
variable {m n : Type*} [Fintype m] [Fintype n]
variable {𝕜 : Type*} [SeminormedRing 𝕜]

lemma norm_vecMulVec_le (v : m → 𝕜) (w : n → 𝕜) :
    ‖Matrix.vecMulVec v w‖ ≤ ‖v‖ * ‖w‖ :=
  (Matrix.norm_le_iff (by positivity)).mpr fun i j =>
    (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w j)
      (norm_nonneg _) (norm_nonneg _))

lemma norm_dotProduct_ultra [IsUltrametricDist 𝕜] (x y : m → 𝕜) :
    ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
    ((Matrix.norm_le_iff (by positivity)).mp (norm_vecMulVec_le x y)) i i

lemma norm_trace_ultra {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (A : Matrix m m E) : ‖A.trace‖ ≤ ‖A‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun _ _ => A.norm_entry_le_entrywise_sup_norm

end

section
variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]
variable {𝕜 : Type} [NormedField 𝕜] [IsUltrametricDist 𝕜]

lemma norm_matMul_le (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.norm_le_iff (by positivity)).mpr fun i j =>
    (norm_dotProduct_ultra (A i) (Bᵀ j)).trans (mul_le_mul
      (norm_le_pi_norm (fun i => A i) i)
      ((norm_le_pi_norm (fun j => Bᵀ j) j).trans_eq B.norm_transpose)
      (norm_nonneg _) (norm_nonneg _))

lemma norm_mulVec_le (A : Matrix m n 𝕜) (x : n → 𝕜) :
    ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (norm_dotProduct_ultra (A i) x).trans <|
      mul_le_mul_of_nonneg_right (norm_le_pi_norm (fun i => A i) i) (norm_nonneg _)

lemma norm_vecMul_le (A : Matrix m n 𝕜) (x : m → 𝕜) :
    ‖x ᵥ* A‖ ≤ ‖x‖ * ‖A‖ := by
  rw [← Matrix.mulVec_transpose, mul_comm]
  simpa only [Matrix.norm_transpose] using norm_mulVec_le Aᵀ x

variable {a b : ℝ}

theorem norm_matMul_le_of_le {A : Matrix l m 𝕜} {B : Matrix m n 𝕜}
    (h : ‖A‖ ≤ a) (k : ‖B‖ ≤ b) : ‖A * B‖ ≤ a * b :=
  (norm_matMul_le A B).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_mulVec_le_of_le {A : Matrix m n 𝕜} {x : n → 𝕜}
    (h : ‖A‖ ≤ a) (k : ‖x‖ ≤ b) : ‖A *ᵥ x‖ ≤ a * b :=
  (norm_mulVec_le A x).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

end

/-! ## Determinant estimates -/

section
variable {n : Type*} [Fintype n]
variable {𝕜 : Type*} [NormedField 𝕜] [IsUltrametricDist 𝕜]

lemma norm_det_le [DecidableEq n] (A : Matrix n n 𝕜) :
    ‖A.det‖ ≤ ‖A‖ ^ Fintype.card n := by
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ..)).trans
  rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun _ _ => A.norm_entry_le_entrywise_sup_norm

lemma norm_adjugate_le {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) :
    ‖A.adjugate‖ ≤ ‖A‖ ^ (d - 1) := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    refine (norm_det_le _).trans ?_
    rw [Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Matrix.norm_le_iff (norm_nonneg _)).2 fun _ _ => A.norm_entry_le_entrywise_sup_norm) _

lemma norm_inv_matrix_le {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) :
    ‖A⁻¹‖ ≤ ‖A.det‖⁻¹ * ‖A‖ ^ (d - 1) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_left (norm_adjugate_le A) (by positivity)

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) 𝕜} {D B : ℝ}

lemma norm_inv_matrix_bound (hd : 0 < D) (det : D ≤ ‖A.det‖) (h : ‖A‖ ≤ B) :
    ‖A⁻¹‖ ≤ D⁻¹ * B ^ (d - 1) :=
  (norm_inv_matrix_le _).trans (mul_le_mul (inv_anti₀ hd det)
    (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity) (by positivity))

lemma norm_inv_matrix_bound' (hd : 0 < D) (det : D⁻¹ ≤ ‖A.det‖) (h : ‖A‖ ≤ B) :
    ‖A⁻¹‖ ≤ D * B ^ (d - 1) := by
  simpa only [inv_inv] using norm_inv_matrix_bound (inv_pos.mpr hd) det h

lemma norm_inv_matrix_unit (det : 1 ≤ ‖A.det‖) (h : ‖A‖ ≤ B) :
    ‖A⁻¹‖ ≤ B ^ (d - 1) := by
  simpa only [inv_one, one_mul] using norm_inv_matrix_bound zero_lt_one det h

end

/-! ## Ratios -/

section

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
variable (A B : Matrix n n R) {U : Matrix n n R}

lemma ratio_cancel (hu : IsUnit U.det) :
    A * U * (B * U)⁻¹ = A * B⁻¹ := by
  rw [Matrix.mul_inv_rev, mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]

lemma ratio_cancel_inv (hu : IsUnit U.det) :
    A * U⁻¹ * (B * U⁻¹)⁻¹ = A * B⁻¹ :=
  ratio_cancel A B (by simpa using hu)

lemma inv_ratio (hu : IsUnit U.det) :
    (A * U⁻¹)⁻¹ = U * A⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu]

end

lemma norm_ratio_bound {𝕜 : Type} [NormedField 𝕜] [IsUltrametricDist 𝕜] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) 𝕜} {P : ℝ} (ha : A.det = 1) (hb : B.det = 1)
    (h : ‖A * B⁻¹‖ ≤ P) : ‖B * A⁻¹‖ ≤ P ^ (d - 1) := by
  rw [← inv_ratio A (by simp [hb])]
  exact norm_inv_matrix_unit (by simp [ha, hb]) h

/-! ## Inverse action -/

section
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

theorem inv_mulVec (A : Matrix n n R) (h : IsUnit A.det) (x) : A⁻¹ *ᵥ A *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]

theorem mulVec_inv (A : Matrix n n R) (h : IsUnit A.det) (x) : A *ᵥ A⁻¹ *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

theorem invT_mulVec (A : Matrix n n R) (h : IsUnit A.det) (x) : A⁻¹ᵀ *ᵥ Aᵀ *ᵥ x = x := by
  rw [Matrix.transpose_nonsing_inv]
  exact inv_mulVec _ (by rwa [Matrix.det_transpose]) x

theorem mulVec_invT (A : Matrix n n R) (h : IsUnit A.det) (x) : Aᵀ *ᵥ A⁻¹ᵀ *ᵥ x = x := by
  rw [Matrix.transpose_nonsing_inv]
  exact mulVec_inv _ (by rwa [Matrix.det_transpose]) x

theorem inv_mulVec_eq_iff {A : Matrix n n R} (h : IsUnit A.det) {x y} :
    A⁻¹ *ᵥ x = y ↔ x = A *ᵥ y :=
  ⟨fun e => e ▸ (mulVec_inv A h x).symm, fun e => e ▸ inv_mulVec A h y⟩

end

section
variable {𝕜 : Type} [NormedField 𝕜] [IsUltrametricDist 𝕜] {C : ℝ}

lemma norm_le_inv_mulVec {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} {B : Matrix n m 𝕜} (h : B * A = 1) (hb : ‖B‖ ≤ C) (v) :
    ‖v‖ ≤ C * ‖A *ᵥ v‖ := by
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using
    norm_mulVec_le_of_le hb (le_refl ‖A *ᵥ v‖)

lemma norm_le_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) 𝕜}
    (det : 1 ≤ ‖A.det‖) (h : ‖A‖ ≤ C) (x) :
    ‖x‖ ≤ C ^ (d - 1) * ‖A *ᵥ x‖ :=
  have hu : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (one_pos.trans_le det))
  norm_le_inv_mulVec (Matrix.nonsing_inv_mul _ hu) (norm_inv_matrix_unit det h) x

end

section
variable {K m : Type*} [NormedField K] [Fintype m] [DecidableEq m]
  {A : Matrix m m K} {b : ℝ}

/-- Lower bound on the action implies invertibility (no determinant estimates needed). -/
lemma unit_of_norm_lower (h : ∀ v, ‖v‖ ≤ b * ‖A *ᵥ v‖) : IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w e
  have k := h (v - w)
  rw [Matrix.mulVec_sub, e, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at k
  exact sub_eq_zero.mp k

lemma inv_of_norm_lower (h : ∀ v, ‖v‖ ≤ b * ‖A *ᵥ v‖) (hb : 0 ≤ b) : ‖A⁻¹‖ ≤ b := by
  refine (Matrix.norm_le_iff hb).mpr (fun i j => ?_)
  have k := h (A⁻¹ *ᵥ Pi.single j 1)
  rw [mulVec_inv _ (unit_of_norm_lower h), Pi.norm_single,
    norm_one, mul_one, Matrix.mulVec_single_one] at k
  exact (norm_le_pi_norm (A⁻¹.col j) i).trans k
end

end AsymptoticField

namespace AsymptoticField
open Matrix

/-! ## Determinant identities -/

variable {n R : Type*} [Fintype n] [DecidableEq n]

section
variable [CommRing R]

theorem adj_mulVec (A : Matrix n n R) (v) :
    A.adjugate *ᵥ (A *ᵥ v) = A.det • v := by
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

theorem mulVec_adj (A : Matrix n n R) (v) :
    A *ᵥ (A.adjugate *ᵥ v) = A.det • v := by
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

variable {A : Matrix n n R}

theorem mulVec_injective_det_unit (h : IsUnit A.det) : Function.Injective A.mulVec :=
  Function.LeftInverse.injective (AsymptoticField.inv_mulVec A h)

theorem mulVec_injective_det_one (h : A.det = 1) : Function.Injective A.mulVec :=
  mulVec_injective_det_unit (h.symm ▸ isUnit_one)

theorem inv_of_det_one (h : A.det = 1) : A⁻¹ = A.adjugate := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]

theorem mul_inv_of_det_one (h : A.det = 1) : A * A⁻¹ = 1 :=
  A.mul_nonsing_inv (h.symm ▸ isUnit_one)

theorem inv_mul_of_det_one (h : A.det = 1) : A⁻¹ * A = 1 :=
  A.nonsing_inv_mul (h.symm ▸ isUnit_one)

theorem mul_adj_cancel (h : A.det = 1) : A * A.adjugate = 1 := by
  rw [Matrix.mul_adjugate, h, one_smul]

theorem adj_mul_cancel (h : A.det = 1) : A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, h, one_smul]

theorem mulVec_adj_cancel (h : A.det = 1) (v) : A *ᵥ (A.adjugate *ᵥ v) = v := by
  rw [mulVec_adj, h, one_smul]

theorem adj_mulVec_cancel (h : A.det = 1) (v) : A.adjugate *ᵥ (A *ᵥ v) = v := by
  rw [adj_mulVec, h, one_smul]

end

theorem adj_of_det_ne [Field R] {A : Matrix n n R} (h : A.det ≠ 0) :
    A.adjugate = A.det • A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ h, one_smul]

end AsymptoticField

end

end OAI.Analysis
