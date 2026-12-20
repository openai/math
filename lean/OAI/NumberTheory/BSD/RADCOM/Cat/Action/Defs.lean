module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cut

/-!
# Actions with strict faithful forgetful functor

For the restriction category, with action by the neutral category.

Here an `Action` is a strict right action of an abelian tensor sheet N
on an abelian sheet R, equipped with a faithful exact forgetful functor
R → N preserving this action strictly. This makes it easy to check
equations on R.

Notation: if `a : R.Action N`, then `X ⋆[a] Y` for objects,
`f ⋆[a] g` for arrows and `U ⋆[a] V` for cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- A strict right action on R by N, with forgetful functor. -/
structure Action (R N : Sheet) [R.Ab] [N.Ab] [N.Tensor] where
  forget : R.Map N
  total : forget.Total
  [pp : forget.PP]
  reflects : forget.Reflects
  add : forget.StrictAdd
  sub : forget.StrictSub
  quot : forget.StrictQuot
  ob : R.Ob → N.Ob → R.Ob
  arr : R.Arr → N.Arr → R.Arr
  src' (f g) : (arr f g).src = ob f.src g.src
  tgt' (f g) : (arr f g).tgt = ob f.tgt g.tgt
  forget_ob' (X Y) : forget.ob (ob X Y) = forget.ob X * Y
  forget_arr' (f g) : forget.arr (arr f g) = forget.arr f * g
  assoc' (X Y Z) : ob (ob X Y) Z = ob X (Y * Z)
  unit' (X) : ob X 1 = X

attribute [instance] Action.total Action.pp Action.reflects Action.add Action.sub Action.quot

variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor]

class Action.Op (a : R.Action N) (α : Type 1) (β : outParam (Type 1)) where
  star : α → β → α

scoped notation:70 X:70 " ⋆[" a "] " Y:71 => Action.Op.star a X Y

namespace Action

variable (a : R.Action N)

instance : Op a R.Ob N.Ob := ⟨a.ob⟩

instance : Op a R.Arr N.Arr := ⟨a.arr⟩

def cut (U : R.Cut) (V : N.Cut) : R.Cut :=
  Cut.extend (fun X T =>
    Cut.extend (fun Y S => (X.incl T ⋆[a] Y.incl S).im) V) U

instance : Op a R.Cut N.Cut := ⟨a.cut⟩

@[simp] lemma src_star (f : R.Arr) (g : N.Arr) :
    (f ⋆[a] g).src = f.src ⋆[a] g.src := a.src' ..

@[simp] lemma tgt_star (f : R.Arr) (g : N.Arr) :
    (f ⋆[a] g).tgt = f.tgt ⋆[a] g.tgt := a.tgt' ..

@[simp] lemma ob_star (X : R.Ob) (Y : N.Ob) :
    a.forget.ob (X ⋆[a] Y) = a.forget.ob X * Y := a.forget_ob' ..

@[simp] lemma arr_star (f : R.Arr) (g : N.Arr) :
    a.forget.arr (f ⋆[a] g) = a.forget.arr f * g := a.forget_arr' ..

lemma assoc_ob (X : R.Ob) (Y Z : N.Ob) :
    X ⋆[a] Y ⋆[a] Z = X ⋆[a] (Y * Z) := a.assoc' ..

@[simp] lemma unit_ob (X : R.Ob) :
    X ⋆[a] 1 = X := a.unit' ..

end Action
end OAI.NumberTheory.BSD.RADCOM.Sheet
