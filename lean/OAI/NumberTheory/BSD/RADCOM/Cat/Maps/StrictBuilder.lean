module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-! Strict symmetric monoidal structure builder. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Ob Arr

variable {C D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D)

structure StrictData : Prop where
  dom_one : F.Dom 1
  dom_mul {X Y} : F.Dom X → F.Dom Y → F.Dom (X*Y)
  ob_one : F.ob 1 = 1
  arr_mul (f g : C.Arr) :
    F.Dom f.src → F.Dom f.tgt → F.Dom g.src → F.Dom g.tgt →
      F.arr (f*g) = F.arr f * F.arr g
  arr_swap (X Y) : F.Dom X → F.Dom Y →
    F.arr (X.swap Y) = (F.ob X).swap (F.ob Y)

theorem strictData [F.Total]
    (one : F.ob 1 = 1)
    (mul : ∀ f g, F.arr (f*g) = F.arr f * F.arr g)
    (swap : ∀ X Y, F.arr (X.swap Y) = (F.ob X).swap (F.ob Y)) : F.StrictData where
  dom_one := Total.all _
  dom_mul _ _ := Total.all _
  ob_one := one
  arr_mul f g _ _ _ _ := mul f g
  arr_swap X Y _ _ := swap X Y

namespace StrictData
variable {F} (h : F.StrictData)
include h

theorem ob_mul {X Y} (x : F.Dom X) (y : F.Dom Y) :
    F.ob (X*Y) = F.ob X * F.ob Y := by
  simpa only [src_arr, src_swap] using congrArg Arr.src (h.arr_swap X Y x y)

def split (F : C.Map D) (X Y : C.Ob) : D.Arr :=
  (F.ob X * F.ob Y).id ⊚ (F.ob (X*Y)).id

theorem split_eq {X Y} (x : F.Dom X) (y : F.Dom Y) :
    split F X Y = (F.ob X * F.ob Y).id := by
  rw [split, h.ob_mul x y, comp_id (src_id _)]

theorem split_one_left (X) (x : F.Dom X) :
    1 * (F.ob X).id ⊚ split F 1 X = (F.ob X).id := by
  rw [h.split_eq h.dom_one x, h.ob_one, one_mul, one_mul, comp_id (src_id _)]

theorem split_one_right (X) (x : F.Dom X) :
    (F.ob X).id * 1 ⊚ split F X 1 = (F.ob X).id := by
  rw [h.split_eq x h.dom_one, h.ob_one, mul_one, mul_one, comp_id (src_id _)]

theorem assoc (X Y Z) (x : F.Dom X) (y : F.Dom Y) (z : F.Dom Z) :
    split F X Y * (F.ob Z).id ⊚ split F (X*Y) Z =
      (F.ob X).id * split F Y Z ⊚ split F X (Y*Z) := by
  rw [h.split_eq x y, h.split_eq y z, h.split_eq (h.dom_mul x y) z,
    h.split_eq x (h.dom_mul y z), h.ob_mul x y, h.ob_mul y z,
    ← id_mul, ← id_mul, mul_assoc]

theorem natural (f g : C.Arr) (fx : F.Dom f.src) (fy : F.Dom f.tgt)
    (gx : F.Dom g.src) (gy : F.Dom g.tgt) :
    F.arr f * F.arr g ⊚ split F f.src g.src = split F f.tgt g.tgt ⊚ F.arr (f*g) := by
  rw [h.split_eq fx gx, h.split_eq fy gy, h.arr_mul _ _ fx fy gx gy,
    comp_id (by rw [src_mul, src_arr, src_arr]), id_comp (by rw [tgt_mul, tgt_arr, tgt_arr])]

theorem swap (X Y) (x : F.Dom X) (y : F.Dom Y) :
    (F.ob X).swap (F.ob Y) ⊚ split F X Y = split F Y X ⊚ F.arr (X.swap Y) := by
  rw [h.split_eq x y, h.split_eq y x, h.arr_swap _ _ x y,
    comp_id (src_swap ..), id_comp (tgt_swap ..)]

theorem unit_prop : ((1:D.Arr) :ₒ F.ob 1 ⟶ 1) ∧ (1:D.Arr).Iso := by
  rw [h.ob_one]
  exact ⟨one_on, iso_one⟩

theorem split_iso (X Y) (x : F.Dom X) (y : F.Dom Y) : (split F X Y).Iso := by
  rw [h.split_eq x y]
  exact iso_id _

@[instance_reducible] def sym (h : F.StrictData) : F.Sym where
  dom_one := h.dom_one
  dom_mul := h.dom_mul
  unit := 1
  split := split F
  unit_on := h.unit_prop.1
  split_on _ _ := ⟨rfl, rfl⟩
  unit_iso := h.unit_prop.2
  split_iso := h.split_iso
  split_one_mul := h.split_one_left
  split_mul_one := h.split_one_right
  split_assoc := h.assoc
  natural := h.natural
  swap := h.swap

theorem strictMul : let := h.sym; F.StrictMul :=
  let := h.sym
  ⟨rfl, fun _ _ => h.split_eq⟩

end StrictData
end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
