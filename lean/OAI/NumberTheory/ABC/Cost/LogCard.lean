module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Log-cardinality formulas, useful for tensor layouts. -/

public section

namespace OAI.NumberTheory.ABC.Cost

open Real (log)

lemma log_nat_card_prod (X : Type*) (Y : Type*) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    log (Nat.card (X × Y)) = log (Nat.card X) + log (Nat.card Y) := by
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

lemma log_nat_card_fun (X : Type*) (Y : Type*) [Finite X] :
    log (Nat.card (X → Y)) = Nat.card X * log (Nat.card Y) := by
  rw [Nat.card_fun, Nat.cast_pow, Real.log_pow]

lemma log_card_prod (X : Type*) (Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    log (Fintype.card (X × Y)) = log (Fintype.card X) + log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_prod X Y

lemma log_card_fun (X : Type*) (Y : Type*) [DecidableEq X] [Fintype X] [Fintype Y] :
    log (Fintype.card (X → Y)) = Fintype.card X * log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_fun X Y

end OAI.NumberTheory.ABC.Cost
