module

public import OAI.NumberTheory.Beal.PrimitiveSum

@[expose] public section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal

/-- Primitive solutions excluded at signature `(i,j,k)` in all orders. -/
def Exclude (i j k : ℕ) : Prop :=
  ∀ ⦃a b c : ℕ⦄, ¬PrimitiveSum (a^i) (b^j) (c^k)

/-- An exponent is reduced if it is an odd prime or four. -/
def ReducedExponent (i : ℕ) : Prop := 3 ≤ i ∧ (i.Prime ∨ i = 4)

end OAI.NumberTheory.Beal
