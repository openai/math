module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Good

/-! # Existence of a good model -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter

/-- Additional closure properties: cokernel of good mono; torsion subobject. -/
structure GoodStable {I : Type} (U : UFrame I) (R : I → Arith) : Prop where
  coker {X Y Z : ∀ i, (R i).C} : Good U X → Good U Y →
    (∀ᶠ i in U.f, ∃ f : Mor (X i) (Y i), ∃ g : Mor (Y i) (Z i), ShortExactA f g) → Good U Z
  tor_sub {X Y : ∀ i, (R i).C} : Good U Y →
    (∀ᶠ i in U.f, IsTorsion (X i) ∧ ∃ f : Mor (X i) (Y i), f.Monic) → Good U X

class GoodModelAPI : Prop where
  stable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
      (_p : Passage U R S) :
    GoodStable U R
  model {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
      (p : Passage U R S) :
    Nonempty (GoodModel p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
