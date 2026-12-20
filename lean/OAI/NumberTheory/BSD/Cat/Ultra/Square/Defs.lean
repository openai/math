module

public import OAI.NumberTheory.BSD.Cat.Ultra.Defs
public import OAI.NumberTheory.BSD.Cat.FunDefs
public import OAI.NumberTheory.BSD.Cat.Compose

/-!
# Squares for transports

A commuting square of additive functors, with horizontal arrows
both transports (`T` top, `B` bottom). Vertical arrows (L)
(left, family) and (R) (right) ordinary. In addition reindexing
by `ρ` on the left. Includes a natural isomorphism as data, and that
the left arrow sends top-admissible families to bottom-admissible families.

The square gives a predicate `Compat` on quadruples of links. For instance
it describes compatibility of a bundle link at the top/bottom with taking
fibers via vertical maps. Downstream: given links for left, top and
one of bottom or right, we can uniquely solve for the remaining link.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}

structure Square (ρ : κ → ι) (L : ∀ j, AddFun (C (ρ j)) (D j)) (R : AddFun C' D')
    (T : Transport C C') (B : Transport D D') where
  adm {X} (h : T.adm X) : B.adm fun j => (L j).obj (X (ρ j))
  app {X} (h : T.adm X) : R.obj (T.obj h) ≅ₒ B.obj (adm h)
  naturality {X Y} (h : T.adm X) (k : T.adm Y) (f : ∀ i, X i ⟶ₒ Y i) :
    (app k).hom ∘ₒ R.map (T.map h k f) =
    B.map (adm h) (adm k) (fun j => (L j).map (f (ρ j))) ∘ₒ (app h).hom

namespace Square

variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)} {R : AddFun C' D'}
  {T : Transport C C'} {B : Transport D D'} (σ : Square ρ L R T B)

variable {X : ∀ i, (C i).Obj} {x : C'.Obj} {Y : ∀ j, (D j).Obj} {y : D'.Obj}

/-- Compatibility of four links via the square. -/
structure Compat (l : ∀ j, (L j).Link (X (ρ j)) (Y j)) (r : R.Link x y)
    (t : T.Link X x) (b : B.Link Y y) : Prop where
  comm : b.iso.hom ∘ₒ B.map (σ.adm t.adm) b.adm (fun j => (l j).iso.hom) ∘ₒ
    (σ.app t.adm).hom = r.iso.hom ∘ₒ R.map t.iso.hom

end Square
end OAI.NumberTheory.ShaFiniteness.Stage.Transport
