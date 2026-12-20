module

public import OAI.NumberTheory.BSD.C11.C.Surf.Cross
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Arithmetic of surface sampling

For the surface interpolation we work where all matrices (initial and
label-adjusted) are strictly diagonally dominant and positive definite.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.C11.Weave
open Matrix Filter Finset

abbrev FormMat := Matrix (Fin 2) (Fin 2) ℤ

structure Big (M : FormMat) : Prop where
  symm : M.IsSymm
  hor : |M 0 1| < M 0 0
  ver : |M 0 1| < M 1 1

def val (M : FormMat) (w : Fin 2 → ℤ) := w ⬝ᵥ (M *ᵥ w)

lemma val_add (M N : FormMat) (w) : val (M+N) w = val M w + val N w := by
  simp only [val, add_mulVec, dotProduct_add]

lemma val_eq (M : FormMat) (w) :
    val M w =
      M 0 0 * (w 0)^2 + M 0 1 * (w 0 * w 1) + M 1 0 * (w 1 * w 0) + M 1 1 * (w 1)^2 := by
  simp only [val, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma val_hor (M : FormMat) : val M ![1,0] = M 0 0 := by simp [val_eq]
lemma val_ver (M : FormMat) : val M ![0,1] = M 1 1 := by simp [val_eq]

variable {M : FormMat} {w : Fin 2 → ℤ}

lemma Big.val_diag (h : Big M) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ val M ![1, ε] = M 0 0 + M 1 1 - 2 * |M 0 1| := by
  rcases le_total 0 (M 0 1) with ha | ha
  · refine ⟨-1,.inr rfl,?_⟩
    rw [val_eq, h.symm.apply 0 1, abs_of_nonneg ha]; simp; ring
  · refine ⟨1,.inl rfl,?_⟩
    rw [val_eq, h.symm.apply 0 1, abs_of_nonpos ha]; simp; ring

lemma sqs_pos (hw : w ≠ 0) : 0 < (w 0)^2 + (w 1)^2 := by
  by_contra! h
  apply hw
  ext i
  change w i = 0
  fin_cases i
  · change w 0 = 0; nlinarith
  · change w 1 = 0; nlinarith

lemma Big.val_pos (h : Big M) (hw : w ≠ 0) : 0 < val M w := by
  have a := mul_nonneg
    (show 0 ≤ M 0 0 - |M 0 1| - 1 by have := h.hor; omega) (sq_nonneg (w 0))
  have b := mul_nonneg
    (show 0 ≤ M 1 1 - |M 0 1| - 1 by have := h.ver; omega) (sq_nonneg (w 1))
  rw [val_eq, h.symm.apply 0 1]
  rcases le_total 0 (M 0 1) with ha|ha
  · rw [abs_of_nonneg ha] at a b
    linarith only [a,b,sqs_pos hw, mul_nonneg ha (sq_nonneg (w 0 + w 1))]
  · rw [abs_of_nonpos ha] at a b
    linarith only [a,b,sqs_pos hw, mul_nonneg (neg_nonneg.mpr ha) (sq_nonneg (w 0 - w 1))]

lemma Big.posDef (h : Big M) : M.PosDef := by
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  refine ⟨h.symm, fun w hw => ?_⟩
  rw [star_trivial]
  exact h.val_pos hw

lemma Big.card_cross (h : Big M) {S}
    (hs : Cross (M 0 0) (M 1 1) |M 0 1| S) :
    (#S:ℤ) = M.det := by
  rw [hs.card, sq_abs, det_fin_two, h.symm.apply 0 1]; ring

def box (m n : ℕ) : FormMat := diagonal ![(m:ℤ),n]

@[simp] lemma box_b (m n) : box m n 0 0 = m := by simp [box]
@[simp] lemma box_h (m n) : box m n 1 1 = n := by simp [box]
@[simp] lemma box_l (m n) : box m n 0 1 = 0 := by simp [box]

lemma box_symm (m n) : (box m n).IsSymm := isSymm_diagonal _

lemma box_val_self (m : ℕ) (hw : w ≠ 0) : (m:ℤ) ≤ val (box m m) w := by
  rw [val_eq, (box_symm ..).apply 0 1, box_b, box_h, box_l]
  nlinarith [sqs_pos hw, show 0 ≤ (m:ℤ) by positivity]

lemma eventually_box_big (hm : M.IsSymm) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≥ N, ∀ n ≥ N, Big (box m n + M) := by
  filter_upwards [eventually_gt_atTop (|M 0 1| - M 0 0).toNat,
    eventually_gt_atTop (|M 0 1| - M 1 1).toNat] with N hN₁ hN₂ m hm' n hn
  refine ⟨(box_symm ..).add hm, ?_, ?_⟩
  · rw [Matrix.add_apply, Matrix.add_apply, box_l, box_b, zero_add]; omega
  · rw [Matrix.add_apply, Matrix.add_apply, box_l, box_h, zero_add]; omega

variable {ℓ : Type} [Finite ℓ]

def Testable (T : ℓ → FormMat) (M : FormMat) :=
  Big M ∧ ∀ i, Big (M + T i)

lemma eventually_testable (T : ℓ → FormMat) (hT : ∀ i, (T i).IsSymm) :
    ∀ᶠ N : ℕ in atTop, ∀ i, ∀ m ≥ N, ∀ n ≥ N, Testable T (box m n - T i) := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [eventually_box_big (hT i).neg,
    eventually_all.mpr fun j => eventually_box_big ((hT i).neg.add (hT j))]
    with N hai haj m hm n hn
  rw [sub_eq_add_neg]
  exact ⟨hai m hm n hn, fun j => by rw [add_assoc]; exact haj j m hm n hn⟩

lemma val_mean {T : ℓ → FormMat} {a : ℓ → ℝ}
    (hT : ∀ x y, ∑ᶠ i, a i * (T i x y) = 0) (w) :
    ∑ᶠ i, a i * val (T i) w = 0 := by
  cases nonempty_fintype ℓ
  simp only [finsum_eq_sum_of_fintype] at *
  simp only [val_eq]
  push_cast
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, hT]
  ring

private lemma det_shift (M T : FormMat) :
    (M+T).det = M.det + T.det + T 0 0 * M 1 1 + T 1 1 * M 0 0 -
      T 0 1 * M 1 0 - T 1 0 * M 0 1 := by
  simp only [det_fin_two, Matrix.add_apply]; ring

lemma det_mean {T : ℓ → FormMat} {a : ℓ → ℝ}
    (hT : ∀ x y, ∑ᶠ i, a i * (T i x y) = 0)
    (hd : ∑ᶠ i, a i * (T i).det = 0) (M : FormMat) :
    ∑ᶠ i, a i * (M + T i).det = (∑ᶠ i, a i) * M.det := by
  cases nonempty_fintype ℓ
  simp only [finsum_eq_sum_of_fintype] at *
  simp only [det_shift]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul]
  simp only [mul_add, mul_sub, ← mul_assoc, sum_add_distrib, sum_sub_distrib, ← sum_mul, hT, hd]
  ring

end OAI.NumberTheory.BSD.C11.Weave
