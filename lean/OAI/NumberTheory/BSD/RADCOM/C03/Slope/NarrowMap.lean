module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.StrictBuilder

/-! Inclusion functor of a wide subcategory. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Ab]

def narrowIncl (C : Sheet) [C.Ab] (P : C.Ob → Prop) [Wide P] : (C.narrow P).Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob := Ob.widen
  arr := Arr.widen
  src_arr _ := rfl
  tgt_arr _ := rfl
  arr_id' _ _ := rfl
  arr_add' _ _ _ _ _ := rfl
  arr_comp' _ _ _ _ _ _ := rfl

variable {P : C.Ob → Prop} [Wide P]

local notation "D" => C.narrow P
local notation "ι" => C.narrowIncl P

instance : (ι).Total := ⟨fun _ => trivial⟩

instance : (ι).PP where
  cut := Cut.widen
  bot := rfl
  sup := widen_sup
  full X _ := widen_full X
  inf U V _ _ _ _ := widen_inf U V
  map f U _ _ _ := widen_map f U
  comap f U _ _ _ := widen_comap f U

@[simp] theorem narrowIncl_ob (X : (D).Ob) : (ι).ob X = X.widen := rfl
@[simp] theorem narrowIncl_arr (f : (D).Arr) : (ι).arr f = f.widen := rfl
@[simp] theorem narrowIncl_cut (U : (D).Cut) : (ι).cut U = U.widen := rfl

instance : (ι).StrictAdd where
  zero := rfl
  fst _ _ _ _ := rfl
  snd _ _ _ _ := rfl

instance : (ι).StrictSub := ⟨fun _ _ _ _ _ => rfl⟩
instance : (ι).StrictQuot := ⟨fun _ _ _ _ _ => rfl⟩
instance : (ι).Faithful := ⟨fun _ _ _ h => Arr.widen_injective h⟩
instance : (ι).Reflects := ⟨fun _ _ _ _ _ => id⟩

instance : (ι).Full where
  surj X Y _ _ g h :=
    ⟨g.narrow (by rw [h.src]; exact X.widen_property) (by rw [h.tgt]; exact Y.widen_property),
     widen_on.mp h, rfl⟩

theorem narrowIncl_embeds_of_sub
    (sub : ∀ X U, P X → P (X.sub U)) : (ι).Embeds := by
  refine { cut_surj := ?_ }
  intro X _ U u
  have h := (narrow_iff X.widen_property u).mpr (sub _ _ X.widen_property)
  exact ⟨U.narrow h, u, rfl⟩

variable [C.Tensor] [WideTensor P]

theorem narrowIncl_strictData : (ι).StrictData :=
  (ι).strictData rfl Arr.widen_mul widen_swap

instance : (ι).Sym := narrowIncl_strictData.sym
instance : (ι).StrictMul := narrowIncl_strictData.strictMul

variable [C.Tag] [WideTag P]

instance : (ι).StrictTag := ⟨fun _ _ _ => rfl⟩
instance : (ι).Strict where

end OAI.NumberTheory.BSD.RADCOM.Sheet
