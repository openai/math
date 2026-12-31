module

public import OAI.NumberTheory.Langlands.RelA
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Recover

/-!
# Recovering arrows by generic linear relations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S}
variable {A A' : ∀ i, (R i).Bundle} {B B' : S.Bundle}

/-- Rank-limit of relations. -/
structure Rel (b : Bridge p A B) (b' : Bridge p A' B')
    (r : ∀ i, RelA (A i).gen (A' i).gen) (s : RelA B.gen B'.gen) : Prop where
  cut : (b.bip b').Cut (fun i => (r i).sb) s.sb

/-- Relations recovering an integral graph. -/
structure Lifts (b : Bridge p A B) (b' : Bridge p A' B')
    (r : ∀ i, RelA (A i).gen (A' i).gen) (f : Mor B.obj B'.obj) : Prop where
  recover : (b.bip b').Recover (fun i => (r i).sb) (B.map B' f).graph

variable {b : Bridge p A B} {b' : Bridge p A' B'}
variable {r : ∀ i, RelA (A i).gen (A' i).gen} {f : Mor B.obj B'.obj}

theorem Lifts.rel (h : b.Lifts b' r f) : b.Rel b' r (B.map B' f).asRel :=
  ⟨h.recover.cut⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
