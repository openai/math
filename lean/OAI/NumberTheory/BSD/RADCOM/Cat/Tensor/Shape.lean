module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

structure Shape (C : Sheet) [C.Ab] [C.Tensor] [C.Tag] where
  Lab : Type 1
  obj : Lab → C.Ob
  [monoid : Monoid Lab]
  zero : Lab
  plus : Lab → Lab → Lab
  tag : Lab → ℝ → Lab
  sub : Lab → C.Cut → Lab
  quot : Lab → C.Cut → Lab
  obj_one : obj 1 = 1
  obj_mul (a b) : obj (a*b) = obj a * obj b
  obj_zero : obj zero = 0
  obj_plus (a b) : obj (plus a b) = obj a ⊞ obj b
  obj_tag (a r) : obj (tag a r) = (obj a).tag r
  obj_sub (a u) : obj (sub a u) = (obj a).sub u
  obj_quot (a u) : obj (quot a u) = (obj a).quot u
  eq_zero (a) : obj a = 0 → a = zero
  commute_tag (a b) {r s : ℝ} : r ≠ s → Commute (tag a r) (tag b s)
  sub_inf (a u) : sub a (u ⊓ (obj a).full) = sub a u
  quot_inf (a u) : quot a (u ⊓ (obj a).full) = quot a u
  sub_full (a) : sub a (obj a).full = a
  quot_bot (a) : quot a ⊥ = a

attribute [instance] Shape.monoid

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag]

structure Shape.IsSection (S : C.Shape) (l : C.Ob → S.Lab) : Prop where
  obj (X) : S.obj (l X) = X
  one : l 1 = 1
  mul (X Y) : l (X*Y) = l X * l Y
  zero : l 0 = S.zero
  plus (X Y) : l (X ⊞ Y) = S.plus (l X) (l Y)
  tag (X : C.Ob) (r) : l (X.tag r) = S.tag (l X) r
  sub (X : C.Ob) (u) : l (X.sub u) = S.sub (l X) u
  quot (X : C.Ob) (u) : l (X.quot u) = S.quot (l X) u

class FreeShape (C : Sheet) [C.Ab] [C.Tensor] [C.Tag] : Prop where
  split (S : C.Shape) : Function.Surjective S.obj → ∃ l, S.IsSection l

end OAI.NumberTheory.BSD.RADCOM.Sheet
