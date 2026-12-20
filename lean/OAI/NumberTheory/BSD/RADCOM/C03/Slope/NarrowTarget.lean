module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowMap
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-!
# Corestricting to a wide subcategory

For a total functor landing in a wide subcategory, `F.narrowTarget`
is the functor targeting that subcategory. Preserves cut action (assuming
regular source) and strictness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Ob Arr Cut

variable {C D : Sheet} [D.Ab] (F : C.Map D)
    {P : D.Ob → Prop} [Wide P] (h : ∀ X, P (F.ob X))

def narrowTarget : C.Map (D.narrow P) where
  Dom := F.Dom
  dom_zero := F.dom_zero
  dom_plus := F.dom_plus
  dom_iso := F.dom_iso
  ob X := (F.ob X).narrow (h X)
  arr f := (F.arr f).narrow (by rw [src_arr]; exact h _) (by rw [tgt_arr]; exact h _)
  src_arr f := Ob.widen_injective (F.src_arr f)
  tgt_arr f := Ob.widen_injective (F.tgt_arr f)
  arr_id' X d := Arr.widen_injective (F.arr_id' X d)
  arr_add' f g p d e := Arr.widen_injective (F.arr_add' f g p d e)
  arr_comp' f g t d e k := Arr.widen_injective (F.arr_comp' f g t d e k)

-- The construction doesn't require totality yet.

@[simp] theorem widen_ob_narrowTarget (X) :
    ((F.narrowTarget h).ob X).widen = F.ob X := rfl

@[simp] theorem widen_arr_narrowTarget (f) :
    ((F.narrowTarget h).arr f).widen = F.arr f := rfl

instance [F.StrictAdd] : (F.narrowTarget h).StrictAdd where
  zero := Ob.widen_injective (StrictAdd.zero (F := F))
  fst X Y d e := Arr.widen_injective (StrictAdd.fst (F := F) X Y d e)
  snd X Y d e := Arr.widen_injective (StrictAdd.snd (F := F) X Y d e)

section
variable [F.Total]

instance : (F.narrowTarget h).Total := ⟨fun X => Total.all (F := F) X⟩

variable [C.Reg] [F.PP]

include h in
theorem narrow_cut (U : C.Cut) : (F.cut U).Narrow P := by
  induction U using Cut.induction_sup with
  | sup _ _ hu hv => rw [cut_sup]; exact hu.sup hv
  | single X U u =>
    rwₒ [← Ob.im_incl u, cut_im]
    exact narrow_im _ (by rw [src_arr]; exact h _) (by rw [tgt_arr]; exact h _)

instance : (F.narrowTarget h).PP where
  cut U := (F.cut U).narrow (F.narrow_cut h U)
  bot := Cut.widen_injective F.cut_bot
  sup U V := Cut.widen_injective (F.cut_sup U V)
  full X d := Cut.widen_injective (F.cut_full (X := X) d)
  inf _ _ _ d u v := Cut.widen_injective (F.cut_inf d u v)
  map f U d e u := Cut.widen_injective (PP.map (F := F) f U d e u)
  comap f U d e u := Cut.widen_injective (PP.comap (F := F) f U d e u)

@[simp] theorem widen_cut_narrowTarget (U) :
    ((F.narrowTarget h).cut U).widen = F.cut U := rfl

instance [F.StrictSub] : (F.narrowTarget h).StrictSub where
  incl X U d e u := Arr.widen_injective (StrictSub.incl (F := F) X U d e u)

instance [C.Coker] [F.StrictQuot] : (F.narrowTarget h).StrictQuot where
  proj X U d e u := Arr.widen_injective (StrictQuot.proj (F := F) X U d e u)

instance [F.Reflects] : (F.narrowTarget h).Reflects where
  le_of d _ _ u v e := Reflects.le_of (F := F) d u v e

end

variable [C.Tensor] [D.Tensor] [WideTensor P]

section
variable [F.Sym]

instance : (F.narrowTarget h).Sym where
  dom_one := F.splits.dom_one
  dom_mul := F.splits.dom_mul
  unit := F.splits.unit.narrow (by rw [F.splits.unit_on.src]; exact h _)
    (by rw [F.splits.unit_on.tgt]; exact WideTensor.one)
  split X Y := (F.splits.split X Y).narrow (by rw [(F.splits.split_on X Y).src]; exact h _)
    (by rw [(F.splits.split_on X Y).tgt]; exact WideTensor.mul (h _) (h _))
  unit_on := widen_on.mp F.splits.unit_on
  split_on X Y := widen_on.mp (F.splits.split_on X Y)
  unit_iso := widen_iso.mp F.splits.unit_iso
  split_iso X Y d e := widen_iso.mp (F.splits.split_iso X Y d e)
  split_one_mul X d := Arr.widen_injective (F.splits.split_one_mul X d)
  split_mul_one X d := Arr.widen_injective (F.splits.split_mul_one X d)
  split_assoc X Y Z d e k := Arr.widen_injective (F.splits.split_assoc X Y Z d e k)
  natural f g d e k l := Arr.widen_injective (Sym.natural (F := F) f g d e k l)
  swap X Y d e := Arr.widen_injective (Sym.swap (F := F) X Y d e)

@[simp] theorem widen_unit_narrowTarget : (F.narrowTarget h).unit.widen = F.unit := rfl

@[simp] theorem widen_split_narrowTarget (X Y) :
    ((F.narrowTarget h).split X Y).widen = F.split X Y := rfl

instance [F.StrictMul] : (F.narrowTarget h).StrictMul where
  unit_one := Arr.widen_injective (StrictMul.unit_one (F := F))
  split_id X Y d e := Arr.widen_injective (StrictMul.split_id (F := F) X Y d e)

end

variable [C.Tag] [D.Tag] [WideTag P]

instance [F.StrictTag] : (F.narrowTarget h).StrictTag where
  enter X r d := Arr.widen_injective (StrictTag.enter (F := F) X r d)

instance [C.Ab] [F.Total] [F.PP] [F.Sym] [F.Strict] : (F.narrowTarget h).Strict where

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
