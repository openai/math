module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize

/-!
# Existential closure
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- EC of size ≤ Λ; see `amb:ec`. Our convention counts raw size, assumes
trimmed, doesn't specify places. -/
structure EC (R : Arith) (Λ : Cardinal.{0}) : Prop where
  full : Full R
  trimmed : Trimmed R
  size : R.SizeLE Λ
  large : LargeCard Λ
  returns : ∀ {S} [Full S] (m : Map R S), m.Strong → Trimmed S → S.SizeLE Λ →
    Nonempty (ReturnFilter m Λ.ord.cof)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
