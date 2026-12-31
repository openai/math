module

public import OAI.NumberTheory.Langlands.DG.CurrySpec
import OAI.NumberTheory.Langlands.DG.Curry.Spec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Curry

variable (K L : Shape) (D : DGCat)

theorem spec : Spec K L D :=
  spec' K L D

def cur : Cur K L D := (spec K L D).1.choose
def unc : Unc K L D := (spec K L D).2.choose

theorem cur_laws : (cur K L D).Laws := (spec K L D).1.choose_spec
theorem unc_laws : (unc K L D).Laws := (spec K L D).2.choose_spec

end Curry

variable (K L : Shape) (D : DGCat)

/-- Currying. -/
@[instance_reducible]
def curry : Strict (K.tensor L ⤇ D) (K ⤇ L ⤇ D) :=
  (Curry.cur K L D).s.out

/-- Uncurrying. -/
@[instance_reducible]
def uncurry : Strict (K ⤇ L ⤇ D) (K.tensor L ⤇ D) :=
  (Curry.unc K L D).s.out

open Diag Shape.Box

variable {K L D}

theorem curry_ob (f : Diag (K.tensor L) D) (i) :
    ((curry K L D).obj f).ob i = ((L.inr i).pull D).obj f := rfl

theorem uncurry_ob (f : Diag K (L ⤇ D)) (i j) :
    ((uncurry K L D).obj f).ob (i,j) = (f.ob i).ob j := rfl

theorem curry_on (f : Diag (K.tensor L) D) {i k j l}
    (a : K.edge i k) (ha : K.eps a = 0) (x : L.edge j l) :
    eval (((curry K L D).obj f).on a) x = f.on (pair K L a x) :=
  (Curry.cur_laws K L D).on_ker f a ha x

theorem uncurry_on (f : Diag K (L ⤇ D)) {i k j l}
    (a : K.edge i k) (ha : K.eps a = 0) (x : L.edge j l) :
    ((uncurry K L D).obj f).on (pair K L a x) = eval (f.on a) x :=
  (Curry.unc_laws K L D).on_ker f a ha x

theorem uncurry_on_point (f : Diag K (L ⤇ D)) (i) {j l} (x : L.edge j l) :
    ((uncurry K L D).obj f).on (pair K L (K.point i) x) = (f.ob i).on x :=
  (Curry.unc_laws K L D).on_point f i x

theorem eval_curry {f g : Diag (K.tensor L) D} (p : (K.tensor L ⤇ D).hom f g)
    {i k j l} (a : K.edge i k) (x : L.edge j l) :
    eval (eval ((curry K L D).map p) a) x = eval p (pair K L a x) :=
  (Curry.cur_laws K L D).eval_pair p a x

theorem eval_uncurry {f g : Diag K (L ⤇ D)} (p : (K ⤇ L ⤇ D).hom f g)
    {i k j l} (a : K.edge i k) (x : L.edge j l) :
    eval ((uncurry K L D).map p) (pair K L a x) = eval (eval p a) x :=
  (Curry.unc_laws K L D).eval_pair p a x

end OAI.NumberTheory.Langlands.DG
