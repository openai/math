module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Payout

/-!
# Pairings and cuts

Rectangular matrix manipulations for the row geometry of payouts.
A cut is A D B*, usually taking the product of two rows against a response,
or cutting a response down by a row.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Probability.Langlands

open _root_.Matrix Matrix
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

variable {ι m n j : Type*}

section
variable [Fintype ι] [Fintype m] [Fintype n]

@[fun_prop] lemma continuous_tr : Continuous (tr (ι:=ι)) := by unfold tr; fun_prop

@[simp] lemma tr_zero : tr (0 : Matrix ι ι ℂ) = 0 := by simp [tr]

@[simp] lemma tr_one [DecidableEq ι] : tr (1 : Matrix ι ι ℂ) = Fintype.card ι := by
  simp [tr]

@[simp] lemma tr_add (A B : Matrix ι ι ℂ) : tr (A+B) = tr A + tr B := by simp [tr]

@[simp] lemma tr_sub (A B : Matrix ι ι ℂ) : tr (A-B) = tr A - tr B := by simp [tr]

@[simp] lemma tr_neg (A : Matrix ι ι ℂ) : tr (-A) = - tr A := by simp [tr]

@[simp] lemma tr_adj (A : Matrix ι ι ℂ) : tr Aᴴ = tr A := by simp [tr]

@[simp] lemma tr_smul (c : ℝ) (A : Matrix ι ι ℂ) : tr (c • A) = c * tr A := by simp [tr]

@[simp] lemma tr_sum {α : Type*} (s : Finset α) (A : α → Matrix ι ι ℂ) :
    tr (∑ k ∈ s, A k) = ∑ k ∈ s, tr (A k) := by simp [tr, trace_sum]

lemma tr_swap (A : Matrix ι m ℂ) (B : Matrix m ι ℂ) :
    tr (A*B) = tr (B*A) := by rw [tr,trace_mul_comm,tr]

lemma tr_inner (A B : Matrix ι m ℂ) : tr (Aᴴ * B) = ⟪A, B⟫ :=
  (real_inner_eq_re_trace ..).symm

lemma inner_tr (A B : Herm ι) : ⟪A,B⟫ = tr (A.val * B.val) :=
  Herm.inner_eq_trace ..

lemma tr_left_adj (A : Matrix ι m ℂ) : tr (Aᴴ * A) = ‖A‖^2 := by
  rw [tr_inner, real_inner_self_eq_norm_sq]

lemma tr_right_adj (A : Matrix ι m ℂ) : tr (A * Aᴴ) = ‖A‖^2 := by
  rw [tr_swap, tr_left_adj]

lemma tr_inner_mul (Q : Matrix ι m ℂ) (A : Matrix m n ℂ) (B : Matrix ι n ℂ) :
    tr (Q * (A * Bᴴ)) = ⟪B, Q*A⟫ := by
  rw [← Matrix.mul_assoc, tr_swap, tr_inner]

lemma IsProj.one [DecidableEq ι] : IsProj (1 : Matrix ι ι ℂ) :=
  ⟨conjTranspose_one, Matrix.one_mul _⟩

lemma IsProj.tr {P : Matrix ι ι ℂ} (h : IsProj P) (A : Matrix ι ι ℂ) :
    tr (P * A * P) = tr (P * A) := by
  rw [tr_swap, ← Matrix.mul_assoc, h.idem]

end

/-- Two-sided cut A X B*. -/
def cut [Fintype m] [Fintype n] (A : Matrix ι m ℂ) (X : Matrix m n ℂ)
    (B : Matrix j n ℂ) : Matrix ι j ℂ :=
  A * X * Bᴴ

section
variable [Fintype m] [Fintype n]
  (A A' : Matrix ι m ℂ) (X X' : Matrix m n ℂ) (B B' : Matrix j n ℂ) (c : ℝ)

@[simp] lemma cut_zero_left : cut (0 : Matrix ι m ℂ) X B = 0 := by simp [cut]

@[simp] lemma cut_add_left : cut (A + A') X B = cut A X B + cut A' X B := by
  simp [cut, Matrix.add_mul]

@[simp] lemma cut_sub_left : cut (A - A') X B = cut A X B - cut A' X B := by
  simp [cut, Matrix.sub_mul]

@[simp] lemma cut_neg_left : cut (-A) X B = - cut A X B := by simp [cut]

@[simp] lemma cut_smul_left : cut (c • A) X B = c • cut A X B := by simp [cut]

@[simp] lemma cut_zero_mid : cut A (0 : Matrix m n ℂ) B = 0 := by simp [cut]

@[simp] lemma cut_add_mid : cut A (X + X') B = cut A X B + cut A X' B := by
  simp [cut, Matrix.add_mul, Matrix.mul_add]

@[simp] lemma cut_sub_mid : cut A (X - X') B = cut A X B - cut A X' B := by
  simp [cut, Matrix.sub_mul, Matrix.mul_sub]

@[simp] lemma cut_neg_mid : cut A (-X) B = - cut A X B := by simp [cut]

@[simp] lemma cut_smul_mid : cut A (c • X) B = c • cut A X B := by simp [cut]

@[simp] lemma cut_zero_right : cut A X (0 : Matrix j n ℂ) = 0 := by simp [cut]

@[simp] lemma cut_add_right : cut A X (B + B') = cut A X B + cut A X B' := by
  simp [cut, Matrix.mul_add]

@[simp] lemma cut_sub_right : cut A X (B - B') = cut A X B - cut A X B' := by
  simp [cut, Matrix.mul_sub]

@[simp] lemma cut_neg_right : cut A X (-B) = - cut A X B := by simp [cut]

@[simp] lemma cut_smul_right : cut A X (c • B) = c • cut A X B := by simp [cut]

@[simp] lemma cut_sum_mid {α : Type*} (s : Finset α) (X : α → Matrix m n ℂ) :
    cut A (∑ k ∈ s, X k) B = ∑ k ∈ s, cut A (X k) B := by
  simp [cut, Matrix.sum_mul, Matrix.mul_sum]

@[simp] lemma cut_one_mid [DecidableEq m] (B : Matrix j m ℂ) :
    cut A 1 B = A * Bᴴ := by simp [cut]

@[simp] lemma cut_adj : (cut A X B)ᴴ = cut B Xᴴ A := by simp [cut, Matrix.mul_assoc]

variable {p q : Type*}

lemma cut_left [Fintype ι] (U : Matrix p ι ℂ) :
    cut (U * A) X B = U * cut A X B := by simp [cut, Matrix.mul_assoc]

lemma cut_right [Fintype j] (V : Matrix q j ℂ) :
    cut A X (V * B) = cut A X B * Vᴴ := by simp [cut, Matrix.mul_assoc]

lemma cut_cut [Fintype ι] [Fintype j] (U : Matrix p ι ℂ) (V : Matrix q j ℂ) :
    cut U (cut A X B) V = cut (U * A) X (V * B) := by rw [cut_left, cut_right, ← Matrix.mul_assoc]; rfl

lemma cut_pair [Fintype p] (C : Matrix m p ℂ) (D : Matrix n p ℂ) :
    cut A (C * Dᴴ) B = (A*C) * (B*D)ᴴ := by simp [cut, Matrix.mul_assoc]

lemma tr_cut_mul [Fintype ι] [Fintype j] (Y : Matrix j ι ℂ) :
    tr (cut A X B * Y) = tr (X * cut Bᴴ Y Aᴴ) := by
  simp only [cut, Matrix.mul_assoc, conjTranspose_conjTranspose]
  rw [tr_swap]
  simp only [Matrix.mul_assoc]

@[fun_prop] lemma continuous_cut {α : Type*} [TopologicalSpace α]
    {A : α → Matrix ι m ℂ} {X : α → Matrix m n ℂ} {B : α → Matrix j n ℂ}
    (h : Continuous A) (k : Continuous X) (l : Continuous B) :
    Continuous (fun x => cut (A x) (X x) (B x)) := by
  unfold cut; fun_prop

end

end OAI.NumberTheory.Langlands.BlochKato.SW
