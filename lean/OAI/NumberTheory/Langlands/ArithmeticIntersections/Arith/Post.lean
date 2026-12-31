module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Liftable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.AF.AFDefs

/-!
# Through a sequence of additive maps

Abbreviations for recovering relations after applying additive maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {I : Type} {R : I → Arith}

abbrev RelSeq (A B : ∀ i, (R i).Bundle) :=
  ∀ i, RelA (A i).gen (B i).gen

namespace Post

variable {S : I → Arith}
variable (F : ∀ i, AddMap (R i) (S i))

abbrev bundles (A : ∀ i, (R i).Bundle) (i) :=
  (F i).bundle (A i)

variable {A B : ∀ i, (R i).Bundle}

abbrev rel (r : RelSeq A B) : RelSeq (bundles F A) (bundles F B) :=
  fun i => (F i).g.relMap (r i)

/-- Liftability through additive maps. -/
abbrev Liftable (U : UFrame I) (r : RelSeq A B) : Prop :=
  Arith.Liftable U (bundles F A) (bundles F B) (rel F r)

end Post
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
