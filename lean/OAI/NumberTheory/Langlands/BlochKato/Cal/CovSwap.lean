module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Movable
public import OAI.Probability.Langlands.CovarianceProducts

/-!
# Covariance under a signed port swap

The covariance can be arbitrary on the moving port.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
namespace port

open _root_.Matrix Probability.Langlands.Cov

variable {I J K : Type} [DecidableEq K]

@[simp] lemma get_star (s : I ↪ K) : (get ℂ s)ᴴ = put ℂ s := by ext; simp

@[simp] lemma put_star (s : I ↪ K) : (put ℂ s)ᴴ = get ℂ s := by ext; simp

variable [Fintype I] [Fintype J]

@[simp] lemma send_star (s : I ↪ K) (t : J ↪ K) (A : Matrix J I ℂ) :
    (send s t A)ᴴ = send t s Aᴴ := by simp [send_eq, Matrix.mul_assoc]

variable [DecidableEq I] [Fintype K] {s t : I ↪ K} (h : Apart s t)

@[simp] lemma swap_send (u : J ↪ K) (A : Matrix I J ℂ) :
    (swap h).val * send u s A = send u t A := by
  rw [swap_formula]
  simp only [sub_mul, add_mul, send_mul_send, h.symm.send_mul_send,
    one_mul, Matrix.one_mul]
  abel

@[simp] lemma swap_send' (u : J ↪ K) (A : Matrix I J ℂ) :
    (swap h).val * send u t A = - send u s A := by
  rw [swap_formula]
  simp only [sub_mul, add_mul, send_mul_send, h.send_mul_send,
    one_mul, Matrix.one_mul]
  abel

lemma swap_star : (swap (R := ℂ) h).valᴴ = (swap h.symm).val := by
  simp only [swap_formula, conjTranspose_sub, conjTranspose_add, conjTranspose_one, send_star]
  abel

lemma swap_unitary : (swap (R := ℂ) h).val * (swap (R := ℂ) h).valᴴ = 1 := by
  rw [swap_star, swap_formula h.symm]
  simp only [mul_sub, mul_add, mul_one, swap_send, swap_send']
  rw [swap_formula]
  abel

lemma swap_conjugate (A : Matrix I I ℂ) :
    (swap (R := ℂ) h).val * (1 + send s s A) * (swap (R := ℂ) h).valᴴ =
      1 + send t t A := by
  rw [mul_add, mul_one, add_mul, swap_unitary, swap_send]
  congr 1
  simpa only [conjTranspose_mul, send_star, conjTranspose_conjTranspose] using congrArg conjTranspose (swap_send h t Aᴴ)

/-- State identity on unspecified coordinates. -/
def Padded (s : I ↪ K) (Q : Point I) (X : Point K) : Prop :=
  X.val = 1 + send s s (Q.val - 1)

lemma Padded.swap_smul {Q : Point I} {X Y : Point K}
    (x : Padded s Q X) (y : Padded t Q Y) :
    (swap h : Frame K) • X = Y :=
  Point.ext <| by rw [Point.val_smul, x, swap_conjugate, y]

lemma Padded.id (Q : Point I) : Padded (.refl _) Q Q := by
  have hp : put ℂ (.refl I) = 1 := by ext; simp [Matrix.one_apply, eq_comm]
  have hg : get ℂ (.refl I) = 1 := by ext; simp [Matrix.one_apply]
  simp [Padded, send_eq, hp, hg]

variable [DecidableEq J]

lemma Padded.inl {Q : Point I} {X : Point K} (x : Padded s Q X) :
    Padded (s.trans .inl) Q (X.prod (1 : Point J)) := by
  rw [Padded, Point.val_prod, x, Point.val_one, ←send_row, ←send_col, send_eq]
  generalize put ℂ s * (Q.val - 1) * get ℂ s = U
  ext (i|i) (j|j) <;> simp [send_eq, mul_apply, Matrix.one_apply]

lemma Padded.inr {Q : Point I} {X : Point K} (x : Padded s Q X) :
    Padded (s.trans .inr) Q ((1 : Point J).prod X) := by
  rw [Padded, Point.val_prod, x, Point.val_one, ←send_row, ←send_col, send_eq]
  generalize put ℂ s * (Q.val - 1) * get ℂ s = U
  ext (i|i) (j|j) <;> simp [send_eq, mul_apply, Matrix.one_apply]

end port

end OAI.NumberTheory.Langlands.BlochKato.Cal
