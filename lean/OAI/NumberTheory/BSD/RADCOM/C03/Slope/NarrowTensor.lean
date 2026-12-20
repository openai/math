module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Narrow
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Cut

/-! Strict tensor on a wide tensor subcategory. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut
variable {C : Sheet}

class WideTensor [C.Tensor] (P : C.Ob → Prop) : Prop where
  one : P 1
  mul {X Y} : P X → P Y → P (X*Y)

class WideTag [C.Tensor] [C.Tag] (P : C.Ob → Prop) : Prop where
  tag {X} : P X → ∀ r, P (X.tag r)

variable [C.Ab] {P : C.Ob → Prop} [Wide P]

local notation "D" => C.narrow P

instance [C.StrictZero] : (D).StrictZero where
  eq_zero X h := Ob.widen_injective (StrictZero.eq_zero X.widen (congrArg Cut.widen h))
  incl_full X := Arr.widen_injective (StrictZero.incl_full X.widen)
  proj_bot X := Arr.widen_injective (StrictZero.proj_bot X.widen)

variable [C.Tensor] [WideTensor P]

section Monoid

local instance : Monoid (D).Ob where
  one := (1 : C.Ob).narrow WideTensor.one
  mul a b := (a.widen*b.widen).narrow (WideTensor.mul a.widen_property b.widen_property)
  one_mul a := Ob.widen_injective (one_mul a.widen)
  mul_one a := Ob.widen_injective (mul_one a.widen)
  mul_assoc a b c := Ob.widen_injective (mul_assoc a.widen b.widen c.widen)

local instance : Monoid (D).Arr where
  one := (1 : C.Arr).narrow
    (by rw [← Tensor.id_one]; exact WideTensor.one)
    (by rw [← Tensor.id_one]; exact WideTensor.one)
  mul a b := (a.widen*b.widen).narrow
    (by rw [Tensor.src_mul]; exact (a.src*b.src).widen_property)
    (by rw [Tensor.tgt_mul]; exact (a.tgt*b.tgt).widen_property)
  one_mul a := Arr.widen_injective (one_mul a.widen)
  mul_one a := Arr.widen_injective (mul_one a.widen)
  mul_assoc a b c := Arr.widen_injective (mul_assoc a.widen b.widen c.widen)

instance : (D).Tensor where
  braid X Y := (Tensor.braid X.widen Y.widen).narrow
    (by rw [(Tensor.braid_on _ _).src]; exact (X*Y).widen_property)
    (by rw [(Tensor.braid_on _ _).tgt]; exact (Y*X).widen_property)
  src_mul f g := Ob.widen_injective (Tensor.src_mul f.widen g.widen)
  tgt_mul f g := Ob.widen_injective (Tensor.tgt_mul f.widen g.widen)
  id_one := Arr.widen_injective (Tensor.id_one (C := C))
  id_mul X Y := Arr.widen_injective (Tensor.id_mul X.widen Y.widen)
  comp_mul_comp {f g h k} h₁ h₂ := by
    have := Tensor.comp_mul_comp (f := f.widen) (g := g.widen) (h := h.widen) (k := k.widen)
      (congrArg Ob.widen h₁) (congrArg Ob.widen h₂)
    exact Arr.widen_injective this
  add_mul {f g} par h := by
    have := Tensor.add_mul (f := f.widen) (g := g.widen) (widen_on.mpr par) h.widen
    exact Arr.widen_injective this
  braid_on X Y := widen_on.mp (Tensor.braid_on X.widen Y.widen)
  braid_braid X Y := Arr.widen_injective (Tensor.braid_braid X.widen Y.widen)
  braid_nat f g := Arr.widen_injective (Tensor.braid_nat f.widen g.widen)
  braid_mul X Y Z := Arr.widen_injective (Tensor.braid_mul X.widen Y.widen Z.widen)

end Monoid

@[simp] theorem Ob.widen_one : (1 : (D).Ob).widen = 1 := rfl
@[simp] theorem Arr.widen_one : (1 : (D).Arr).widen = 1 := rfl
@[simp] theorem Ob.widen_mul (X : (D).Ob) (Y : (D).Ob) : (X * Y).widen = X.widen * Y.widen := rfl
@[simp] theorem Arr.widen_mul (f : (D).Arr) (g : (D).Arr) :
    (f * g).widen = f.widen * g.widen := rfl
@[simp] theorem Ob.widen_swap (X : (D).Ob) (Y : (D).Ob) :
    (X.swap Y).widen = X.widen.swap Y.widen := rfl

instance [C.RightExact] : (D).RightExact where
  epi X _ e := widen_epi.mp (RightExact.epi X.widen (widen_epi.mpr e))
  exact X _ _ h e := widen_exact.mp (RightExact.exact X.widen (widen_exact.mpr h) (widen_epi.mpr e))

theorem Ob.flat_of_widen {X : (D).Ob} (h : X.widen.Flat) : X.Flat :=
  fun _ _ e => widen_exact.mp (h (widen_exact.mpr e))

instance [C.Biexact] : (D).Biexact where
  flat X := flat_of_widen (Biexact.flat X.widen)

theorem apart_widen {X Y : (D).Ob} : X.widen.Apart Y.widen ↔ X.Apart Y := by
  rw [Apart, Apart, ← widen_swap, ← Ob.widen_mul, ← widen_id, Arr.widen_inj]

section Tag
variable [C.Tag] [WideTag P]

instance : (D).Tag where
  tagged X r := (X.widen.tag r).narrow (WideTag.tag X.widen_property r)
  enter X r := (Tag.enter X.widen r).narrow
    (by rw [(Tag.enter_on _ _).src]; exact X.widen_property)
    (by rw [(Tag.enter_on _ _).tgt]; exact WideTag.tag X.widen_property r)
  enter_on X r := widen_on.mp (Tag.enter_on X.widen r)
  enter_iso X r := widen_iso.mp (Tag.enter_iso X.widen r)
  apart X Y _ _ h := apart_widen.mp (Tag.apart X.widen Y.widen h)

@[simp] theorem Ob.widen_tag (X : (D).Ob) (r) : (X.tag r).widen = X.widen.tag r := rfl
@[simp] theorem Ob.widen_enter (X : (D).Ob) (r) :
    (X.enter r).widen = X.widen.enter r := rfl

end Tag

variable [C.Rectangle]

private theorem narrow_im_mul (f g : (D).Arr) :
    (f.im.widen * g.im.widen).Narrow P := by
  have h := (f*g).im.widen_property
  rw [widen_im, Arr.widen_mul, im, Tensor.src_mul, Rectangle.full_mul,
    Rectangle.map_mul le_rfl le_rfl] at h
  exact h

theorem narrow_mul_widen (U V : (D).Cut) : (U.widen * V.widen).Narrow P := by
  induction U using Cut.induction_sup with
  | sup _ _ h k => rw [widen_sup, Rectangle.sup_mul]; exact h.sup k
  | single X U u =>
    induction V using Cut.induction_sup with
    | sup _ _ h k => rw [widen_sup, Rectangle.mul_sup]; exact h.sup k
    | single Y V v =>
      rw [← Reg.incl_im X U u, ← Reg.incl_im Y V v]
      exact narrow_im_mul _ _

theorem Cut.Narrow.mul {U V : C.Cut} (u : U.Narrow P) (v : V.Narrow P) :
    (U * V).Narrow P :=
  narrow_mul_widen (U.narrow u) (V.narrow v)

section Rectangle

local instance : Monoid (D).Cut where
  one := (1 : C.Cut).narrow (by rw [← Rectangle.full_one]; exact narrow_full WideTensor.one)
  mul a b := (a.widen*b.widen).narrow (narrow_mul_widen a b)
  one_mul a := Cut.widen_injective (one_mul a.widen)
  mul_one a := Cut.widen_injective (mul_one a.widen)
  mul_assoc a b c := Cut.widen_injective (mul_assoc a.widen b.widen c.widen)

@[simp] theorem Cut.widen_one : (1 : (D).Cut).widen = 1 := rfl
@[simp] theorem Cut.widen_mul (U : (D).Cut) (V : (D).Cut) :
    (U * V).widen = U.widen * V.widen := rfl

instance : (D).Rectangle where
  full_one := Cut.widen_injective (Rectangle.full_one (C := C))
  full_mul X Y := Cut.widen_injective (Rectangle.full_mul X.widen Y.widen)
  bot_mul U := Cut.widen_injective (Rectangle.bot_mul U.widen)
  mul_bot U := Cut.widen_injective (Rectangle.mul_bot U.widen)
  sup_mul U V W := by
    apply Cut.widen_injective
    simp only [Cut.widen_mul, widen_sup, Rectangle.sup_mul]
  mul_sup U V W := by
    apply Cut.widen_injective
    simp only [Cut.widen_mul, widen_sup, Rectangle.mul_sup]
  map_mul {f g U V} u v := by
    have := Rectangle.map_mul (f := f.widen) (g := g.widen)
      (U := U.widen) (V := V.widen) u v
    exact Cut.widen_injective this
  map_swap {X Y U V} u v := by
    have := Rectangle.map_swap (X := X.widen) (Y := Y.widen)
      (U := U.widen) (V := V.widen) u v
    exact Cut.widen_injective this

end Rectangle

instance [C.FlatRects] : (D).FlatRects where
  inf_mul {X Y U V W} u v w := by
    have := FlatRects.inf_mul (X := X.widen) (Y := Y.widen)
      (U := U.widen) (V := V.widen) (W := W.widen) u v w
    exact Cut.widen_injective this
  comap_mul {f Y U V} u v := by
    have := FlatRects.comap_mul (f := f.widen) (Y := Y.widen)
      (U := U.widen) (V := V.widen) u v
    exact Cut.widen_injective this

instance [C.PureRects] : (D).PureRects where
  exchange {X Y U V} u v := by
    have := PureRects.exchange (X := X.widen) (Y := Y.widen)
      (U := U.widen) (V := V.widen) u v
    exact Cut.widen_injective this

end OAI.NumberTheory.BSD.RADCOM.Sheet
