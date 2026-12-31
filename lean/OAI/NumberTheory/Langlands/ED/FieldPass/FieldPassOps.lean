module

public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}
  {d : Type} [Fintype d]
  {A : ∀ i, Diagram d (R i).B} {B : Diagram d S.B}

namespace FieldPass

/-- Compare to an isomorphic limit. -/
def via {C : Diagram d S.B} (h : FieldPass p A B) (i : ∀ W, IsoA (B W) (C W))
    (nat : B.Natural C Set.univ (fun W => (i W).hom)) : FieldPass p A C where
  bridge W := (h.bridge W).via (S.obj.iso (i W))
  map {W V} f := by
    have k := (h.map f).via (i W) (i V)
    rw [nat (Set.mem_univ W) (Set.mem_univ V)] at k
    simpa using k

/-- Tensor a spectator on the right of the diagram. -/
def tensor {X : ∀ i, (R i).B} {Y : S.B} (h : FieldPass p A B) (b : Bridge p X Y) :
    FieldPass p (fun i => (A i).post (tRight (X i))) (B.post (tRight Y)) where
  bridge W := (h.bridge W).tensor b
  map f := (h.map f).tensor b.arrives_aid

def diagonal {T : Arith} {p : Passage U (fun _ => T) S}
    {m : Map T S} (e : Diagonal p m) (C : Diagram d T.B) :
    FieldPass p (fun _ => C) (C.post m.bundleAF) where
  bridge W := e.bridge (C W)
  map f := e.mor _ _ (C.map f)

end FieldPass
end OAI.NumberTheory.Langlands.ED
