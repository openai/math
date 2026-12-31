module

public import OAI.NumberTheory.Langlands.PiCat
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-!
# Pointwise tensor functor on product subcategories, allowing reindexing

Objects are definitionally pointwise (at `.instances`). Arrows, including
the tensor comparison maps, are pointwise also (at normal transparency).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FullSub

open scoped Ac

variable {I J : Type*} {C : I → Ac} {D : J → Ac}
variable [∀ i, Tensor (C i)] [∀ j, Tensor (D j)]
variable (P : FullSub (Ac.pi C)) (Q : FullSub (Ac.pi D))
variable [P.MulClosed] [P.UnitClosed] [Q.MulClosed] [Q.UnitClosed]

/-- Precompose with the strict evaluation. -/
@[instance_reducible]
def atCoord {E : Ac} [Tensor E] (i : I) (F : TFun (C i) E) : TFun P.cat E where
  toAF := (P.incl.seq (Ac.eval _ i)).seq F.toAF
  mul X Y := F.mul (X.1 i) (Y.1 i)
  mul_nat f g := F.mul_nat ((P.incl.map f).coord i) ((P.incl.map g).coord i)
  assoc X Y Z := F.assoc (X.1 i) (Y.1 i) (Z.1 i)
  braid X Y := F.braid (X.1 i) (Y.1 i)
  unit := F.unit
  lunit X := F.lunit (X.1 i)
  runit X := F.runit (X.1 i)

variable (r : J → I) (F : ∀ j, TFun (C (r j)) (D j))

@[instance_reducible]
def piTFun (h : ∀ X : P.cat, Q.mem (Ac.piObj fun j => F j (X.1 (r j)))) :
    TFun P.cat Q.cat :=
  { Q.liftT (.pi fun j => P.atCoord (r j) (F j)) h with
    obj X := ⟨Ac.piObj fun j => F j (X.1 (r j)), h X⟩ }

variable (h : ∀ X : P.cat, Q.mem (Ac.piObj fun j => F j (X.1 (r j))))

lemma piTFun_obj (X : P.cat) (j : J) :
    (P.piTFun Q r F h X).1 j = F j (X.1 (r j)) := rfl

lemma piTFun_map {X Y : P.cat} (f : Mor X Y) (j : J) :
    (Q.incl.map ((P.piTFun Q r F h).map f)).coord j =
      (F j).map ((P.incl.map f).coord (r j)) := rfl

lemma piTFun_mul (X Y : P.cat) (j : J) :
    (Q.incl.map ((P.piTFun Q r F h).mul X Y).hom).coord j =
      ((F j).mul (X.1 (r j)) (Y.1 (r j))).hom := rfl

lemma piTFun_unit (j : J) :
    (Q.incl.map (P.piTFun Q r F h).unit.hom).coord j =
      (F j).unit.hom := rfl

end OAI.NumberTheory.Langlands.FullSub
