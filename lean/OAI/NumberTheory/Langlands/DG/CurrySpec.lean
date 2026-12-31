module

public import OAI.NumberTheory.Langlands.DG.Data
public import OAI.NumberTheory.Langlands.DG.TensorShape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v

structure StrictData (C : DGCat.{u}) (D : DGCat.{v}) (f : C.Obj → D.Obj) where
  map {X Y} : Chain (C.hom X Y) (D.hom (f X) (f Y))
  map_id (X) : map (C.id X) = D.id _
  map_comp {X Y T} (g : C.hom Y T) (h : C.hom X Y) :
    map (C.comp g h) = D.comp (map g) (map h)

abbrev StrictData.out {C : DGCat.{u}} {D : DGCat.{v}} {f} (x : StrictData C D f) :
    Strict C D := { x with obj := f }

abbrev Strict.asData {C : DGCat.{u}} {D : DGCat.{v}} (F : Strict C D) :
    StrictData C D F.obj := { F with }


namespace Curry
open Diag Shape Shape.Box

variable (K L : Shape) (D : DGCat)

/-- Currying. Definitional vertex action. -/
structure Cur where
  c (f : Diag (K.tensor L) D) :
    MCData K (L ⤇ D) (fun i => ((L.inr i).pull D).obj f)
  s : StrictData (K.tensor L ⤇ D) (K ⤇ L ⤇ D) (fun f => (c f).out)

structure Cur.Laws {K L D} (R : Cur K L D) : Prop where
  on_ker (f) {i k j l} (a : K.edge i k) (ha : K.eps a = 0) (x : L.edge j l) :
    eval ((R.c f).out.on a) x = f.on (pair K L a x)
  eval_pair {f g} (p : (K.tensor L ⤇ D).hom f g)
      {i k j l} (a : K.edge i k) (x : L.edge j l) :
    eval (eval (R.s.map p) a) x = eval p (pair K L a x)

/-- Uncurrying. -/
structure Unc where
  c (f : Diag K (L ⤇ D)) : MCData (K.tensor L) D (fun z => (f.ob z.1).ob z.2)
  s : StrictData (K ⤇ L ⤇ D) (K.tensor L ⤇ D) (fun f => (c f).out)

structure Unc.Laws {K L D} (R : Unc K L D) : Prop where
  on_ker (f) {i k j l} (a : K.edge i k) (ha : K.eps a = 0) (x : L.edge j l) :
    (R.c f).out.on (pair K L a x) = eval (f.on a) x
  on_point (f) (i) {j l} (x : L.edge j l) :
    (R.c f).out.on (pair K L (K.point i) x) = (f.ob i).on x
  eval_pair {f g} (p : (K ⤇ L ⤇ D).hom f g)
      {i k j l} (a : K.edge i k) (x : L.edge j l) :
    eval (R.s.map p) (pair K L a x) = eval (eval p a) x

def Spec : Prop := (∃ r : Cur K L D, r.Laws) ∧ ∃ r : Unc K L D, r.Laws

end Curry
end OAI.NumberTheory.Langlands.DG
