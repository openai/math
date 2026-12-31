module

public import OAI.NumberTheory.Langlands.ArrowSys.System

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArrowSys

/-- A function on predicates that can be computed by grading along
biproducts. We ask invariance under the canonical swap and associator,
but *not* necessarily general isomorphisms, so that e.g. the value
may change under arbitrary linear coordinate change. -/
structure Grading {C : Ac} {P : C → Type _} [∀ X, PartialOrder (P X)] (A : ArrowSys P)
    {R : Type*} [AddCommGroup R] (d : ∀ X, P X → R) : Prop where
  split {X Y} (x : P (bip X Y)) : d _ x = d X (A.fst x) + d Y (A.ker x)
  swap {X Y} (x : P (bip X Y)) : d _ (A.tr (bip.swap X Y) x) = d _ x
  assoc {X Y Z} (x : P (bip (bip X Y) Z)) : d _ (A.tr (bip.assoc X Y Z) x) = d _ x

end OAI.NumberTheory.Langlands.ArrowSys
