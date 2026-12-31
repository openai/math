module

public import OAI.NumberTheory.Langlands.ED.Diagram.Boxing.Box
public import OAI.NumberTheory.Langlands.IsoA.RetractIso

/-!
# Slicing a split event
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open Set
variable {e : Type} [Fintype e]
variable {A : Diagram d R.B} {B : Diagram e R.B} {X : Diagram (d ⊕ e) R.B}

namespace Boxing

variable (i : Boxing A B X) (a : A.Summand) (b : B.Summand) (x : X.Summand)
    (h : ∀ W V, x.proj (W.sum V) ≫ₐ (i.atPair W V).hom =
      (i.atPair W V).hom ≫ₐ a.proj W ⊗ₐ b.proj V)

def restrictIso (W V) : IsoA (x.obj (W.sum V)) (a.obj W ⊗ₒ b.obj V) :=
  (i.atPair W V).retractIso (x.id _)
    (show (a.i W ⊗ₐ b.i V) ≫ₐ (a.p W ⊗ₐ b.p V) = aid _ by
      rw [tMap_seq_tMap, a.id, b.id, tMap_aid])
    (by rw [tMap_seq_tMap]; exact h W V)

def restrict : Boxing a.obj b.obj x.obj where
  hom W V := (i.restrictIso a b x h W V).hom
  inv W V := (i.restrictIso a b x h W V).inv
  hom_inv _ _ _ _ := IsoA.hom_inv _
  inv_hom _ _ _ _ := IsoA.inv_hom _
  natural := by
    intro W W' V V' _ _ _ _ f g
    change x.obj.map _ ≫ₐ x.i _ ≫ₐ (i.atPair W' V').hom ≫ₐ a.p W' ⊗ₐ b.p V' =
      (x.i _ ≫ₐ (i.atPair W V).hom ≫ₐ a.p W ⊗ₐ b.p V) ≫ₐ a.obj.map f ⊗ₐ b.obj.map g
    rw [← Mor.seq_assoc, x.nat_i.univ, Mor.seq_assoc, ← Mor.seq_assoc (X.map _), i.nat]
    simp only [Mor.seq_assoc, tMap_seq_tMap, a.nat_p.univ, b.nat_p.univ]

variable [PencilExtension.{0}] [Division.Laws] {s : Scalar R}
variable {S : Type*} [MeasurableSpace S] {k : X.EMeter S} {E : Set S}
variable {L T : Type*} [MeasurableSpace L] [MeasurableSpace T]
variable {m : A.EMeter L} {n : B.EMeter T} {F : Set L} {G : Set T}

/-- Restrict the splitting at a rectangle. -/
def Rectangle.slice {i : Boxing A B X} (r : i.Rectangle k m n E F G)
    (hx : s.Family univ X) (pk : X.Paints k) (he : MeasurableSet E) :
    Boxing (A.slice m F) (B.slice n G) (X.slice k E) :=
  i.restrict (A.part m F) (B.part n G) (X.part k E) (r.test.sq hx he pk)

end Boxing
end OAI.NumberTheory.Langlands.ED.Diagram
