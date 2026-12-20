module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Typing for tensor calculations; tensor of isomorphisms

Registers monoid associativity and unit laws for wt normalization.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob

attribute [wt] mul_assoc one_mul mul_one

attribute [wt] Arr.src_one Arr.tgt_one Arr.src_mul Arr.tgt_mul
  Ob.src_swap Ob.tgt_swap Ob.src_enter Ob.tgt_enter
  Arr.iso_one Ob.iso_swap Ob.iso_enter
  Cut.mul_le_full Cut.one_le_full
  Ob.one_apart Ob.apart_one Ob.Apart.mul_left Ob.Apart.mul_right Ob.tag_apart

variable {C : Sheet} [C.Tensor] {f g : C.Arr}

@[wt] theorem Arr.Iso.mul (hf : f.Iso) (hg : g.Iso) : (f*g).Iso := by
  constructor
  · apply mono_of_left_inv (g := f.inv * g.inv)
    rwₒ [← comp_mul_comp, hf.inv_comp, hg.inv_comp, src_mul, id_mul]
  · apply epi_of_right_inv (g := f.inv * g.inv)
    rwₒ [← comp_mul_comp, hf.comp_inv, hg.comp_inv, tgt_mul, id_mul]

theorem Arr.Iso.inv_mul (hf : f.Iso) (hg : g.Iso) :
    (f*g).inv = f.inv * g.inv := by
  apply (hf.mul hg).inv_eq_of_right (by wt)
  rwₒ [← comp_mul_comp, hf.comp_inv, hg.comp_inv, tgt_mul, id_mul]

@[simp] theorem Ob.inv_swap (X Y : C.Ob) : (X.swap Y).inv = Y.swap X :=
  (iso_swap ..).inv_eq_of_right (by wt) (by rw [swap_swap, tgt_swap])

@[simp] theorem Arr.inv_one_arr : (1 : C.Arr).inv = 1 :=
  iso_one.inv_eq_of_right (by wt) (by rw [comp_one src_one, tgt_one, id_one])

end OAI.NumberTheory.BSD.RADCOM.Sheet
