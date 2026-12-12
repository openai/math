module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Arithmetic
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Transfer of the arithmetic laws

`basic` and `fieldLaws` establish the arithmetic structures on an event.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (A : Fam C)

def semiringLaws [∀ c, CommSemiring (A c)] [∀ c, CharZero (A c)] :
    Event fun M : ManySortedModel C => M.SemiringLaws A := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · exact add_assoc
  · exact add_comm
  · exact add_zero
  · exact zero_add
  · exact mul_assoc
  · exact mul_comm
  · exact mul_one
  · exact one_mul
  · exact mul_zero
  · exact zero_mul
  · exact mul_add
  · exact add_mul
  · exact pow_zero
  · exact pow_succ
  · exact zero_ne_one
  · exact Nat.cast_injective
  · exact Nat.cast_zero
  · exact Nat.cast_one
  · exact Nat.cast_add
  · exact Nat.cast_mul

def ringLaws [∀ c, CommRing (A c)] [∀ c, CharZero (A c)] :
    Event fun M : ManySortedModel C => M.RingLaws A := by
  at_generic M =>
  have := here% (semiringLaws A)
  constructor <;> transfer <;> intro c
  · exact neg_add_cancel
  · exact sub_eq_add_neg
  · exact Int.cast_injective
  · exact Int.cast_zero
  · exact Int.cast_one
  · exact Int.cast_add
  · exact Int.cast_mul
  · exact Int.cast_natCast

/-- Any internal characteristic-zero field has the desired field structure on an event. -/
def fieldLaws [∀ c, Field (A c)] [∀ c, CharZero (A c)] :
    Event fun M : ManySortedModel C => M.FieldLaws A := by
  at_generic M =>
  have := here% (ringLaws A)
  constructor <;> transfer <;> intro c
  · exact fun x => mul_inv_cancel₀
  · exact div_eq_mul_inv
  · exact inv_zero
  · exact Rat.cast_zero
  · exact Rat.cast_one
  · exact Rat.cast_add
  · exact Rat.cast_mul
  · exact Rat.cast_natCast
  · exact Rat.cast_intCast

def orderLaws [∀ c, CommSemiring (A c)] [∀ c, LinearOrder (A c)]
    [∀ c, IsStrictOrderedRing (A c)] :
    Event fun M : ManySortedModel C => M.OrderLaws A := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · exact le_refl
  · exact fun _ _ _ => le_trans
  · exact fun _ _ => le_antisymm
  · exact le_total
  · exact fun _ _ => lt_iff_le_not_ge
  · exact fun _ _ => min_eq_left
  · exact fun _ _ h => min_eq_right (le_of_not_ge h)
  · exact fun _ _ => max_eq_right
  · exact fun _ _ h => max_eq_left (le_of_not_ge h)
  · exact zero_le_one
  · exact fun _ _ _ h => add_le_add_left h _
  · exact fun _ _ _ => le_of_add_le_add_left
  · exact fun _ _ _ h h' => mul_lt_mul_of_pos_left h' h
  · exact fun _ _ _ => mul_lt_mul_of_pos_right
  · exact fun {_ _} => Nat.cast_le

variable (C)

def logLaws : Event fun M : ManySortedModel C => M.LogLaws := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · exact Real.log_zero
  · exact Real.log_one
  · exact Real.exp_zero
  · exact Real.exp_pos
  · exact Real.log_exp
  · exact Real.exp_log
  · exact Real.exp_add
  · exact Real.exp_neg
  · exact fun {_ _} => Real.exp_le_exp
  · exact Real.log_mul
  · exact Real.log_div
  · exact Real.log_inv
  · exact Real.log_neg_eq_log
  · exact Real.log_pow
  · exact Real.log_le_log
  · exact Real.log_nonneg
  · exact Real.log_pos
  · exact Real.log_nonpos
  · exact Real.log_le_sub_one_of_pos
  · exact Real.exp_one_lt_three

/-- All the basic arithmetic structure holds on an event. -/
def basic : Event fun M : ManySortedModel C => M.Basic := by
  at_generic M =>
  have := here% (logLaws C)
  constructor
  · exact here% (semiringLaws .nat)
  · exact here% (orderLaws .nat)
  · exact here% (ringLaws .int)
  · exact here% (orderLaws .int)
  · exact here% (fieldLaws .rat)
  · exact here% (orderLaws .rat)
  · exact here% (fieldLaws .real)
  · exact here% (orderLaws .real)
  all_goals transfer; intro c
  · exact Nat.succ_eq_add_one
  · exact Nat.zero_le
  · exact fun _ _ => exists_add_of_le
  · exact fun _ _ _ => tsub_le_iff_right
  · exact fun _ _ => Nat.lt_succ_iff
  · exact Nat.cast_id
  · exact fun _ => Int.cast_id
  · exact Rat.cast_id
  · exact fun {_ _} => Int.cast_le
  · exact fun {_ _} => Rat.cast_le

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
