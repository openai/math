module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open Matrix

variable {I J : Type}

/-- Rank-one square. -/
def outer (w : I → ℤ) : Matrix I I ℤ := vecMulVec w w

lemma outer_apply (w : I → ℤ) (i j : I) : outer w i j = w i * w j := rfl

lemma outer_symm (w : I → ℤ) : (outer w).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => mul_comm _ _

@[simp] lemma outer_zero : outer (0 : I → ℤ) = 0 := by
  ext; simp [outer_apply]

@[simp] lemma outer_neg (w : I → ℤ) : outer (-w) = outer w := by
  ext; simp [outer_apply]

lemma outer_smul (n : ℤ) (w : I → ℤ) : outer (n • w) = n^2 • outer w := by
  ext
  simp only [outer_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

section qval
variable [Fintype I] [Fintype J]

def qval (T : Matrix I I ℤ) (w : I → ℤ) : ℤ := w ⬝ᵥ T *ᵥ w

variable (T S : Matrix I I ℤ) (w v : I → ℤ)

@[simp] lemma qval_zero : qval T 0 = 0 := by simp [qval]

@[simp] lemma qval_neg : qval T (-w) = qval T w := by simp [qval, mulVec_neg]

lemma qval_smul (n : ℤ) : qval T (n • w) = n^2 * qval T w := by
  rw [qval, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    qval, sq, mul_assoc]

@[simp] lemma zero_qval : qval 0 w = 0 := by simp [qval]

lemma add_qval : qval (T+S) w = qval T w + qval S w := by simp [qval, add_mulVec]

lemma sub_qval : qval (T-S) w = qval T w - qval S w := by simp [qval, sub_mulVec]

lemma neg_qval : qval (-T) w = -qval T w := by simp [qval, neg_mulVec]

lemma smul_qval (n : ℤ) : qval (n • T) w = n * qval T w := by
  rw [qval, smul_mulVec, dotProduct_smul, smul_eq_mul, qval]

lemma sum_qval {α : Type*} (s : Finset α) (f : α → Matrix I I ℤ) :
    qval (∑ a ∈ s, f a) w = ∑ a ∈ s, qval (f a) w :=
  map_sum (⟨⟨fun T => qval T w, zero_qval _⟩, fun _ _ => add_qval _ _ _⟩ :
    Matrix I I ℤ →+ ℤ) _ _

lemma qval_outer : qval (outer v) w = (v ⬝ᵥ w)^2 := by
  rw [qval, outer, vecMulVec_mulVec]
  rw [dotProduct_smul, dotProduct_comm w, sq]
  simp

lemma qval_single [DecidableEq I] (i : I) : qval T (Pi.single i 1) = T i i := by
  simp [qval,single_dotProduct]

lemma qval_congr (A : Matrix I J ℤ) (x : J → ℤ) :
    qval (Aᵀ * T * A) x = qval T (A *ᵥ x) := by
  rw [qval, qval, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [Fintype J] in
lemma isSymm_congr {T : Matrix I I ℤ} (h : T.IsSymm) (A : Matrix I J ℤ) :
    (Aᵀ * T * A).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, h.eq, transpose_transpose, Matrix.mul_assoc]

omit [Fintype J] in
lemma congr_outer (A : Matrix I J ℤ) :
    Aᵀ * outer w * A = outer (Aᵀ *ᵥ w) := by
  rw [outer, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, outer]

lemma qval_expand :
    qval T w = ∑ i, ∑ j, w i * T i j * w j := by
  simp [qval, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

end qval

abbrev BVec := Fin 2 → ℤ
abbrev BMat := Matrix (Fin 2) (Fin 2) ℤ

def perp (w : BVec) : BVec := ![-w 1, w 0]

@[simp] lemma perp_zero (w : BVec) : perp w 0 = -w 1 := rfl
@[simp] lemma perp_one (w : BVec) : perp w 1 = w 0 := rfl

@[simp] lemma perp_perp (w : BVec) : perp (perp w) = -w := by
  funext i; fin_cases i <;> rfl

lemma perp_dot (w v : BVec) :
    perp w ⬝ᵥ v = w 0 * v 1 - w 1 * v 0 := by
  simp [dotProduct, Fin.sum_univ_two]
  ring

@[simp] lemma perp_dot_self (w : BVec) : perp w ⬝ᵥ w = 0 := by
  rw [perp_dot, mul_comm (w 1), sub_self]

lemma det_add_smul_outer_perp (B : BMat) (n : ℤ) (w : BVec) :
    (B + n • outer (perp w)).det = B.det + n * qval B w := by
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    outer_apply, perp_zero, perp_one, qval_expand, Fin.sum_univ_two]
  ring

lemma det_add_outer_perp (B : BMat) (w : BVec) :
    (B + outer (perp w)).det = B.det + qval B w := by
  simpa using det_add_smul_outer_perp B 1 w

lemma det_sub_outer_perp (B : BMat) (w : BVec) :
    (B - outer (perp w)).det = B.det - qval B w := by
  simpa [sub_eq_add_neg] using det_add_smul_outer_perp B (-1) w

lemma qval_fin_two {B : BMat} (hs : B.IsSymm) (w : BVec) :
    qval B w = B 0 0 * w 0 ^ 2 + B 1 1 * w 1 ^ 2 + 2 * B 0 1 * w 0 * w 1 := by
  simp only [qval_expand, Fin.sum_univ_two, hs.apply 0 1]
  ring

lemma qval_complete {B : BMat} (hs : B.IsSymm) (w : BVec) :
    B 0 0 * qval B w =
      (B 0 0 * w 0 + B 0 1 * w 1)^2 + B.det * w 1 ^ 2 := by
  rw [qval_fin_two hs, det_fin_two, hs.apply 0 1]; ring

lemma det_neg_two (B : BMat) : (-B).det = B.det := by
  simp [det_fin_two]

/-- Sylvester positivity conditions. Pair with symmetry. -/
def BinPos (B : BMat) : Prop := 0 < B 0 0 ∧ 0 < B.det

namespace BinPos

variable {B : BMat} {w : BVec}

lemma det_pos (h : BinPos B) : 0 < B.det := h.2

lemma qval_pos (h : BinPos B) (hs : B.IsSymm) (hn : w ≠ 0) : 0 < qval B w := by
  apply pos_of_mul_pos_right _ h.1.le
  rw [qval_complete hs]
  by_cases h1 : w 1 = 0
  · have h0 : w 0 ≠ 0 := fun he => hn (by funext i; fin_cases i; exact he; exact h1)
    simpa [h1] using sq_pos_of_ne_zero (mul_ne_zero h.1.ne' h0)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.2 (sq_pos_of_ne_zero h1))

lemma qval_nonneg (h : BinPos B) (hs : B.IsSymm) (w : BVec) : 0 ≤ qval B w := by
  rcases eq_or_ne w 0 with rfl | hne
  · simp
  exact (h.qval_pos hs hne).le

lemma diag_pos (h : BinPos B) (hs : B.IsSymm) (i : Fin 2) : 0 < B i i := by
  rw [← qval_single B]
  exact h.qval_pos hs (by simp)

lemma of_qval_pos (hs : B.IsSymm) (h : ∀ x : BVec, x ≠ 0 → 0 < qval B x) : BinPos B := by
  have hb : 0 < B 0 0 := by rw [← qval_single B]; exact h _ (by simp)
  refine ⟨hb, ?_⟩
  let w := ![-B 0 1, B 0 0]
  have hn : w ≠ 0 := by
    intro he
    exact hb.ne' (congrFun he 1)
  have hp := mul_pos hb (h w hn)
  have hz : B 0 0 * w 0 + B 0 1 * w 1 = 0 := by simp [w,mul_comm]
  rw [qval_complete hs, hz, sq, mul_zero, zero_add] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

lemma of_det_pos (hs : B.IsSymm) (hd : 0 < B.det) (hq : 0 < qval B w) : BinPos B := by
  refine ⟨?_,hd⟩
  have hnonneg : 0 ≤ B 0 0 := by
    apply nonneg_of_mul_nonneg_left _ hq
    rw [qval_complete hs]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd.le (sq_nonneg _))
  refine lt_of_le_of_ne hnonneg ?_
  intro he
  rw [det_fin_two, hs.apply 0 1, ← he] at hd
  nlinarith

lemma add_psd (h : BinPos B) (hs : B.IsSymm) {C : BMat}
    (hc : C.IsSymm) (h0 : ∀ x, 0 ≤ qval C x) : BinPos (B+C) :=
  of_qval_pos (hs.add hc) fun x hx => by
    rw [add_qval]
    exact add_pos_of_pos_of_nonneg (h.qval_pos hs hx) (h0 _)

lemma add (h : BinPos B) (hs : B.IsSymm) {C : BMat} (g : BinPos C) (hc : C.IsSymm) :
    BinPos (B+C) := h.add_psd hs hc (g.qval_nonneg hc)

lemma add_smul_outer (h : BinPos B) (hs : B.IsSymm) {n : ℤ} (hn : 0 ≤ n) (w : BVec) :
    BinPos (B + n • outer w) :=
  h.add_psd hs ((outer_symm w).smul n) fun x => by
    rw [smul_qval, qval_outer]
    exact mul_nonneg hn (sq_nonneg _)

lemma add_outer (h : BinPos B) (hs : B.IsSymm) (w : BVec) :
    BinPos (B + outer w) := by simpa using h.add_smul_outer hs (show (0:ℤ) ≤ 1 by decide) w

lemma of_diag_dom (hs : B.IsSymm)
    (h0 : |B 0 1| < B 0 0) (h1 : |B 0 1| < B 1 1) : BinPos B := by
  have hn := abs_nonneg (B 0 1)
  refine ⟨hn.trans_lt h0, ?_⟩
  rw [det_fin_two, hs.apply 0 1, sub_pos, ← sq, ← sq_abs, sq]
  exact mul_lt_mul' h0.le h1 hn (hn.trans_lt h0)

lemma diagonal (d : BVec) (h : ∀ i, 0 < d i) : BinPos (Matrix.diagonal d) :=
  of_diag_dom (Matrix.isSymm_diagonal d) (by simp [h]) (by simp [h])

lemma high_diagonal (B : BMat) (hs : B.IsSymm) :
    ∃ N : ℤ, ∀ d : BVec, (∀ i, N ≤ d i) →
      BinPos (Matrix.diagonal d + B) := by
  let N := |B 0 1| - min (B 0 0) (B 1 1) + 1
  refine ⟨N, fun d hd => ?_⟩
  apply of_diag_dom ((Matrix.isSymm_diagonal d).add hs)
  · simpa using show |B 0 1| < d 0 + B 0 0 by have := hd 0; unfold N at this; omega
  · simpa using show |B 0 1| < d 1 + B 1 1 by have := hd 1; unfold N at this; omega

end BinPos

section blocks
variable {K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma qval_reindex {T : Matrix J J ℤ} {T₁ : Matrix I I ℤ} (e : I ≃ J)
    (h : T.submatrix e e = T₁) (w : J → ℤ) :
    qval T w = qval T₁ (w ∘ e) := by
  rw [← h, qval_expand, qval_expand, ← e.sum_comp]
  simp_rw [← e.sum_comp]
  rfl

lemma qval_blocks {T : Matrix K K ℤ} {T₁ : Matrix I I ℤ} {T₂ : Matrix J J ℤ}
    (e : I ⊕ J ≃ K) (h : T.submatrix e e = fromBlocks T₁ 0 0 T₂) (w : K → ℤ) :
    qval T w = qval T₁ (w ∘ e ∘ Sum.inl) + qval T₂ (w ∘ e ∘ Sum.inr) := by
  rw [qval_reindex e h]
  simp [qval_expand, Fintype.sum_sum_type]

end blocks

section primitive

variable {w : BVec}

lemma ne_zero_of_primitive (h : IsCoprime (w 0) (w 1)) : w ≠ 0 := by
  rintro rfl
  obtain ⟨a,b,h⟩ := h
  simp at h

lemma perp_primitive (h : IsCoprime (w 0) (w 1)) :
    IsCoprime (perp w 0) (perp w 1) :=
  h.symm.neg_left

lemma exists_perp_dot_one (h : IsCoprime (w 0) (w 1)) :
    ∃ v : BVec, perp w ⬝ᵥ v = 1 := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨![-b,a], ?_⟩
  rw [perp_dot, ← h]
  change w 0 * a - w 1 * -b = _
  ring

end primitive

end OAI.NumberTheory.BSD.RADCOM.C11EC
