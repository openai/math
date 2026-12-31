module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

/-- Algebraic numbers; scalars in the division tower. -/
abbrev K0 : Type := AlgClosure ℚ

instance : Countable K0 := by
  rw [← Set.countable_univ_iff]
  exact (Algebraic.countable ℚ K0).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x

noncomputable def K0.I : K0 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : K0) zero_lt_two).choose

@[simp] lemma K0.I_mul_I : K0.I * K0.I = -1 := by
  rw [← sq]
  exact (IsAlgClosed.exists_pow_nat_eq (-1 : K0) zero_lt_two).choose_spec

end OAI.NumberTheory.Langlands.ED
