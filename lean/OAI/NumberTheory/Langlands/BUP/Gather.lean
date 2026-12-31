module

public import OAI.NumberTheory.Langlands.BUP.UltraDef
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.CatLimit

/-!
# From bounded dg ultraproduct to measured ultraproduct

Small interface for evaluating a family of ordinary additive functors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open DG _root_.CategoryTheory
open scoped Ac

variable {I : Type} {U : UFrame I}
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)
variable {E : I → Ac.{0}} [∀ i, Abel (E i)] (P : ULPlan U E)
variable [Serre.Available.{0}]

/-- A functor comparing naturally to componentwise evaluations. -/
structure Gather (F : ∀ i, AF (C i).triCat.ac (E i)) where
  get : AF K.cat.triCat.ac P.cat
  ok (X : K.pre.Obj) : P.ok (fun i => F i ((C i).triCat.pack (X.val i)))
  app (X : K.pre.Obj) :
    IsoA (get (K.cat.triCat.pack (K.ob X))) (P.obj _ (ok X))
  natural {X Y : K.pre.Obj} (f : X ⟶ Y) :
    get.map (K.cat.triCat.packMor (K.q.h.map f)) ≫ₐ (app Y).hom =
      (app X).hom ≫ₐ P.map _ (P.obj _ (ok Y)) fun i =>
        (F i).map ((C i).triCat.packMor ((K.eval i).h.map f))

namespace Gather

variable {K P} {F G : ∀ i, AF (C i).triCat.ac (E i)}

abbrev raw (v : K.Gather P F) (X : K.pre.Obj) : P.cat :=
  P.obj _ (v.ok X)

/-- Compatibility of a transformation with a component family. -/
def Carries (v : K.Gather P F) (w : K.Gather P G)
    (α : ∀ i, AT (F i) (G i)) (a : AT v.get w.get) : Prop :=
  ∀ X : K.pre.Obj, a.app _ ≫ₐ (w.app X).hom =
    (v.app X).hom ≫ₐ P.map _ (w.raw X) fun i => (α i).app _

end Gather
end OAI.NumberTheory.Langlands.BUP
