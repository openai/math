module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Passive

/-!
# Generating from cylinders on two disjoint lists

We take the union of the two families of seeds, extended as cylinders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

variable {S : Space}

def Palette.product (P Q : Palette S) : Palette S where
  base := P.base ⊗ᵥ Q.base
  seed Z := (∃ X, P.seed X ∧ Z = P.base.cyl Q.base X) ∨
            (∃ Y, Q.seed Y ∧ Z = Q.base.cyl P.base Y)
  has := by
    rintro Z (⟨_,x,rfl⟩|⟨_,y,rfl⟩)
    · exact (P.has x).cyl _
    · rw [Ivl.tensor_comm]
      exact (Q.has y).cyl _

variable {P Q : Palette S} {s t : Set Wire}

namespace Bound

variable (p : Bound P s) (q : Bound Q t)
include p q

theorem product : Bound (P.product Q) (s ∪ t) := by
  have l := p.base.mono (Set.subset_union_left (t := t))
  have r := q.base.mono (Set.subset_union_right (s := s))
  refine ⟨p.bare.tensor q.bare,p.loc.union q.loc,l.tensorI r,?_⟩
  rintro Z (⟨_,x,rfl⟩|⟨_,y,rfl⟩)
  · exact l.rectK r ((p.seed x).mono Set.subset_union_left) r.hiK
  · exact r.rectK l ((q.seed y).mono Set.subset_union_right) l.hiK

variable (d : Disjoint s t) {a : Shape} {X Y : Cut S}
include d

theorem extend_left (x : Gen P a X) :
    Gen (P.product Q) a (paint P Q.base a X) :=
  (p.passive q.bare q.loc d.symm q.base).extend rfl
    (fun _ h => Gen.seed (.inl ⟨_,h,rfl⟩)) x

theorem extend_right (y : Gen Q a Y) :
    Gen (P.product Q) a (paint Q P.base a Y) :=
  (q.passive p.bare p.loc d p.base).extend (Ivl.tensor_comm ..)
    (fun _ h => Gen.seed (.inr ⟨_,h,rfl⟩)) y

theorem rect (x : Gen P .one X) (y : Gen Q .one Y) :
    Gen (P.product Q) .one (P.base.rect Q.base X Y) := by
  have hx : P.base.Has X := x.has
  have hy : Q.base.Has Y := y.has
  rw [Ivl.rect_eq hx hy q.bare ⟨_,_,q.loc,p.loc,q.base,p.base,d.symm⟩]
  exact (p.extend_left q d x).inf (p.extend_right q d y)

end Bound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
