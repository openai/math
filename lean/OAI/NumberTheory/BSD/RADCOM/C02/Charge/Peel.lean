module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Shear

/-!
# Matrix normalization for the archimedean charge

Tensor-compatible data `Peel` and its construction for a shear matrix.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge
open Matrix Real
open scoped Kronecker

variable {I J : Type} [Fintype I] [Fintype J]

/-- Put a matrix into normalized form by a cheap triangular change of columns.
Col lengths have controlled logs (`w`, in comparison units).
Covariance with score is at most `f`. -/
public structure Peel [DecidableEq I] (A : Matrix I I ℂ) (z : I → ℝ) (τ f b e : ℝ) where
  U : Matrix I I ℂ
  V : Matrix I I ℂ
  R : Matrix I I ℂ
  T : Matrix I I ℂ
  w : I → ℝ
  normU (i j) : ‖U i j‖ ≤ exp e
  normV (i j) : ‖V i j‖ ≤ exp e
  normR (i j) : ‖R i j‖ ≤ exp e
  normT (i j) : ‖T i j‖ ≤ exp e
  bound (i) : |w i| ≤ b
  zero : ∑ i, w i = 0
  sign {q} (hq : 0 ≤ q) : 0 ≤ ∑ i, exp (q * z i) * w i
  fee : ∑ i, z i * w i ≤ Fintype.card I * f
  vu : V * U = 1
  rt : R * T = 1
  triR (i j) : R i j ≠ 0 → z j ≤ z i
  triT (i j) : T i j ≠ 0 → z j ≤ z i
  eqn : A = U * diagonal (fun i => (exp (τ * w i) : ℂ)) * R

namespace Peel

variable [DecidableEq I] [DecidableEq J]
variable {A : Matrix I I ℂ} {B : Matrix J J ℂ}
variable {z : I → ℝ} {y : J → ℝ} {τ f g b c d e : ℝ}

public lemma dilate (P : Peel A z τ f b e) (hc : 0 ≤ c) :
    Nonempty (Peel A (fun i => c * z i) τ (c * f) b e) := by
  refine ⟨{ P with sign := ?_, fee := ?_, triR := ?_, triT := ?_ }⟩
  · intro q hq
    simpa only [mul_assoc] using P.sign (mul_nonneg hq hc)
  · rw [mul_left_comm]
    simpa only [Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left P.fee hc
  · exact fun i j h => mul_le_mul_of_nonneg_left (P.triR i j h) hc
  · exact fun i j h => mul_le_mul_of_nonneg_left (P.triT i j h) hc

public lemma light {V : Matrix I I ℂ} (he : 0 ≤ e)
    (ha : ∀ i j, ‖A i j‖ ≤ exp e) (hv : ∀ i j, ‖V i j‖ ≤ exp e) (hi : V * A = 1) :
    Nonempty (Peel A z τ 0 0 e) := by
  have idb i j : ‖(1 : Matrix I I ℂ) i j‖ ≤ exp e := by
    rw [one_apply]
    split
    · rw [norm_one]
      exact one_le_exp he
    rw [norm_zero]
    exact (exp_pos e).le
  have tri i j : (1 : Matrix I I ℂ) i j ≠ 0 → z j ≤ z i := by
    by_cases h : i = j <;> simp [one_apply, h]
  refine ⟨⟨A, V, 1, 1, fun _ => 0, ha, hv, idb, idb, ?_, ?_, ?_, ?_, hi, one_mul _, tri, tri, ?_⟩⟩
  all_goals simp

public lemma tensor (P : Peel A z τ f b d) (Q : Peel B y τ g c e) :
    Nonempty (Peel (A ⊗ₖ B) (fun i => z i.1 + y i.2) τ (f + g) (b + c) (d + e)) := by
  have n {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
      (a : ∀ i j, ‖X i j‖ ≤ exp d) (b : ∀ i j, ‖Y i j‖ ≤ exp e)
      (i j) : ‖(X ⊗ₖ Y) i j‖ ≤ exp (d + e) := by
    rw [kroneckerMap_apply, norm_mul, exp_add]
    exact mul_le_mul (a _ _) (b _ _) (norm_nonneg _) (exp_pos _).le
  have tr {X : Matrix I I ℂ} {Y : Matrix J J ℂ}
      (a : ∀ i j, X i j ≠ 0 → z j ≤ z i) (b : ∀ i j, Y i j ≠ 0 → y j ≤ y i)
      (i j) (h : (X ⊗ₖ Y) i j ≠ 0) : z j.1 + y j.2 ≤ z i.1 + y i.2 :=
    add_le_add (a _ _ (left_ne_zero_of_mul h)) (b _ _ (right_ne_zero_of_mul h))
  refine ⟨⟨P.U ⊗ₖ Q.U, P.V ⊗ₖ Q.V, P.R ⊗ₖ Q.R, P.T ⊗ₖ Q.T,
    fun i => P.w i.1 + Q.w i.2, n P.normU Q.normU, n P.normV Q.normV, n P.normR Q.normR,
    n P.normT Q.normT, ?_, ?_, ?_, ?_, ?_, ?_, tr P.triR Q.triR, tr P.triT Q.triT, ?_⟩⟩
  · intro i
    exact (abs_add_le ..).trans (add_le_add (P.bound _) (Q.bound _))
  · simp [Fintype.sum_prod_type, Finset.sum_add_distrib, Q.zero, ← Finset.mul_sum, P.zero]
  · intro q hq
    calc
      0 ≤ (∑ i, exp (q * z i) * P.w i) * (∑ j, exp (q * y j)) +
          (∑ i, exp (q * z i)) * (∑ j, exp (q * y j) * Q.w j) :=
        add_nonneg (mul_nonneg (P.sign hq) (Finset.sum_nonneg fun _ _ => (exp_pos _).le))
          (mul_nonneg (Finset.sum_nonneg fun _ _ => (exp_pos _).le) (Q.sign hq))
      _ = _ := by
        simp only [Fintype.sum_prod_type, mul_add, exp_add, Finset.sum_mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  · simp only [Fintype.sum_prod_type, add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, P.zero, Q.zero, mul_zero,
      nsmul_eq_mul, zero_add, add_zero, Fintype.card_prod, Nat.cast_mul]
    simp_rw [mul_left_comm _ (Fintype.card J : ℝ), ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left P.fee (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left Q.fee (Nat.cast_nonneg _))).trans_eq (by ring)
  · rw [← mul_kronecker_mul, P.vu, Q.vu, one_kronecker_one]
  · rw [← mul_kronecker_mul, P.rt, Q.rt, one_kronecker_one]
  · refine (congrArg₂ (· ⊗ₖ ·) P.eqn Q.eqn).trans ?_
    rw [mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    simp only [mul_add, exp_add, Complex.ofReal_mul]

variable {p : I → Bool} {m : ℝ}

-- Split each log-length L as τ*w + error, scaling uniformly
-- so |w| ≤ b exactly, and folding the error into U.
private lemma shear_nf (hb : 0 ≤ b) (hτ : 0 ≤ τ) (he : 0 < e)
    (hz : ∀ i, z i = if p i then 1 else 0)
    (hm : (Fintype.card {i // p i} : ℝ) = Fintype.card I * m)
    (N : ShearNF p A c) (hc : c ≤ exp (τ * b + e))
    (he' : 2 * Fintype.card I ≤ exp e) :
    Nonempty (Peel (1 + A) z τ (m * b) b e) := by
  let k i := log (N.r i) / (τ * b + e)
  have ht : 0 < τ * b + e := add_pos_of_nonneg_of_pos (mul_nonneg hτ hb) he
  have hi i (h : p i) : 0 ≤ log (N.r i) := log_nonneg (N.high i h).1
  have hk i : |k i| ≤ 1 := by
    rw [abs_div, abs_of_pos ht, div_le_one ht]
    cases h : p i with
    | true =>
      rw [abs_of_nonneg (hi i h)]
      exact (log_le_iff_le_exp (N.pos i)).mpr ((N.high i h).2.trans hc)
    | false =>
      rw [← abs_neg, ← log_inv, abs_of_nonneg (log_nonneg (N.low i h).1)]
      exact (log_le_iff_le_exp (inv_pos.mpr (N.pos i))).mpr ((N.low i h).2.trans hc)
  let w i := b * k i
  have zero : ∑ i, w i = 0 := by
    unfold w k
    simp only [div_eq_mul_inv]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← log_prod (fun i _ => (N.pos i).ne'),
      N.one, log_one, zero_mul, mul_zero]
  have bound i : |w i| ≤ b := by
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_right hb (hk i)
  have tri i j (h : ¬z j ≤ z i) : N.R i j = 0 ∧ N.T i j = 0 := by
    cases a : p i <;> cases b : p j <;> simp [hz, a, b] at h
    exact N.tri i j a b
  refine ⟨⟨N.U * diagonal (fun i => (exp (e * k i) : ℂ)),
    diagonal (fun i => (exp (-(e * k i)) : ℂ)) * N.Uᴴ,
    N.R, N.T, w, ?_, ?_, fun i j => (N.cheap i j).1.trans he', fun i j => (N.cheap i j).2.trans he',
    bound, zero, ?_, ?_, ?_, N.inv, fun i j h => of_not_not fun n => h (tri i j n).1,
    fun i j h => of_not_not fun n => h (tri i j n).2, ?_⟩⟩
  · intro i j
    rw [mul_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (exp_pos _).le (ShearNF.entry_le_one N.gram i j)).trans <|
      exp_le_exp.mpr <| mul_le_of_le_one_right he.le ((le_abs_self _).trans (hk j))
  · intro i j
    rw [diagonal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
      conjTranspose_apply, norm_star, ← mul_neg]
    exact (mul_le_of_le_one_right (exp_pos _).le (ShearNF.entry_le_one N.gram j i)).trans <|
      exp_le_exp.mpr <| mul_le_of_le_one_right he.le ((neg_le_abs _).trans (hk i))
  · intro q hq
    refine zero.ge.trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases h : p i
    · rw [hz, ite_eq_left h, mul_one]
      exact le_mul_of_one_le_left (mul_nonneg hb (div_nonneg (hi i h) ht.le)) (one_le_exp hq)
    simp [hz, h]
  · rw [← mul_assoc, ← hm, ← Fintype.sum_subtype_add_sum_subtype (fun i => p i)]
    simp only [hz, show ∀ i : {i // p i}, p i = true from fun i => i.property, ite_true, one_mul]
    rw [Finset.sum_eq_zero (s := Finset.univ (α := {i // ¬p i}))
      (fun i _ => by rw [ite_eq_right i.property, zero_mul]), add_zero]
    simpa using Finset.sum_le_sum (s := Finset.univ (α := {i // p i}))
      (fun i _ => (le_abs_self _).trans (bound i))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc N.Uᴴ, N.gram, one_mul, diagonal_mul_diagonal]
    simp only [← Complex.ofReal_mul, ← exp_add, neg_add_cancel, exp_zero, Complex.ofReal_one]
    simp
  · rw [Matrix.mul_assoc N.U, diagonal_mul_diagonal]
    have fact i : exp (e * k i + τ * w i) = N.r i := by
      rw [show e * k i + τ * w i = (τ * b + e) * k i by unfold w; ring]
      unfold k
      rw [mul_div_cancel₀ _ ht.ne', exp_log (N.pos i)]
    simpa only [← Complex.ofReal_mul, ← exp_add, fact] using N.eqn

public lemma shear [Nonempty I] (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (hz : ∀ i, z i = if p i then 1 else 0)
    (hm : (Fintype.card {i // p i} : ℝ) = Fintype.card I * m)
    (hd : ∀ i, A i i = 1) (mask : ∀ i j, i ≠ j → A i j ≠ 0 → p i = false ∧ p j = true)
    (hc : 0 ≤ c) (bound : ∀ i j, ‖A i j‖ ≤ exp (τ * b + c)) :
    Nonempty (Peel A z τ (m * b) b ((c + log 3) + 2 * log (Fintype.card I))) := by
  have hcut i j : (A - 1) i j ≠ 0 → p i = false ∧ p j = true := by
    by_cases h : i = j
    · simp [h, hd]
    rw [Matrix.sub_apply, one_apply_ne h, sub_zero]
    exact mask i j h
  have hbnd i j : ‖(A - 1) i j‖ ≤ exp (τ * b + c) := by
    rw [Matrix.sub_apply]
    by_cases h : i = j
    · rw [h, one_apply_eq, hd, sub_self, norm_zero]
      exact (exp_pos _).le
    rw [one_apply_ne h, sub_zero]
    exact bound i j
  obtain ⟨N⟩ := ShearNF.exists_nf hcut (one_le_exp (add_nonneg (mul_nonneg hτ hb) hc)) hbnd
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have ln := log_nonneg hn
  have hn' := zero_lt_one.trans_le hn
  have l3 : 0 < log 3 := log_pos (by norm_num)
  rw [show A = 1 + (A - 1) by abel]
  refine shear_nf hb hτ (by linarith) hz hm N ?_ ?_
  · rw [two_mul]
    simp only [exp_add, exp_log hn', exp_log (by norm_num : (0:ℝ) < 3)]
    exact le_of_eq (by ring)
  · have : 2 * Fintype.card I ≤ exp (log 3 + log (Fintype.card I)) := by
      rw [exp_add, exp_log (by norm_num), exp_log hn']
      exact mul_le_mul_of_nonneg_right (by norm_num) hn'.le
    exact this.trans (exp_le_exp.mpr (by linarith))

end Peel
end OAI.NumberTheory.BSD.RADCOM.Charge
