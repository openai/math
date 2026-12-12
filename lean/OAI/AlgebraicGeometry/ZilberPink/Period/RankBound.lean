module

public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorCost

/-!
# Rank budget

Tensor expression rank bound in terms of stock.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups

lemma card_idx_le (n : Type) [Fintype n] [DecidableEq n] (e : TensorExpr) :
    Fintype.card (e.idx n) ≤ (Fintype.card n + 2)^stock e := by
  let k := Fintype.card n + 2
  have hk : 2 ≤ k := by omega
  change _ ≤ k^_
  induction e with
  | x =>
    rw [stock, pow_one]
    change Fintype.card n ≤ k
    omega
  | one =>
    rw [stock, pow_one]
    change Fintype.card Unit ≤ k
    simp; omega
  | plus e f ihe ihf =>
    change Fintype.card (_ ⊕ _) ≤ _
    rw [Fintype.card_sum, stock, pow_succ]
    have h : 1 ≤ k := by omega
    apply le_trans _ (Nat.mul_le_mul_left _ hk)
    rw [mul_two]
    exact Nat.add_le_add (ihe.trans (Nat.pow_le_pow_right h (by omega)))
      (ihf.trans (Nat.pow_le_pow_right h (by omega)))
  | tens e f ihe ihf =>
    change Fintype.card (_ × _) ≤ _
    rw [Fintype.card_prod, stock]
    have h := Nat.mul_le_mul ihe ihf
    rw [← pow_add] at h
    exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))
  | dual e ih =>
    rw [stock]
    exact ih.trans (Nat.pow_le_pow_right (by omega) (by omega))

end OAI.AlgebraicGeometry.ZilberPink.Period
