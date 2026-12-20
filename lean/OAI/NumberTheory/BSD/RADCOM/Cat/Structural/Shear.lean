module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus

/-!
# Shear and graphs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
open Ob

variable {C : Sheet} {X Y : C.Ob} {f : C.Arr}

def shear (f : C.Arr) : C.Arr :=
  (f.src.fst f.tgt).pair (f.copair f.tgt.id)

@[simp, wt] theorem src_shear (f : C.Arr) : f.shear.src = f.src ⊞ f.tgt := rfl
@[simp, wt] theorem tgt_shear (f : C.Arr) : f.shear.tgt = f.src ⊞ f.tgt := rfl

theorem On.shear (hf : f :ₒ X ⟶ Y) :
    f.shear :ₒ X ⊞ Y ⟶ X ⊞ Y := by wt

theorem shear_zip (f : C.Arr) (x y : C.El) :
    f.shear (f.src.zip f.tgt x y) = f.src.zip f.tgt x (f x + y) := by
  simp [shear, pair_apply, zip]

theorem On.shear_zip (hf : f :ₒ X ⟶ Y) (x y : C.El) :
    f.shear (X.zip Y x y) = X.zip Y x (f x + y) := by
  rw [← hf.src, ← hf.tgt, Arr.shear_zip]

theorem shear_neg (f : C.Arr) :
    f.shear ⊚ (-f).shear = (f.src ⊞ f.tgt).id := by
  have h : -f :ₒ f.src ⟶ f.tgt := by wt
  refine Arr.ext_zip (by wt) ⟨rfl,rfl⟩ fun x _ y _ => ?_
  rw [comp_apply, h.shear_zip, shear_zip, neg_apply, add_neg_cancel_left, id_zip]

theorem neg_shear (f : C.Arr) :
    (-f).shear ⊚ f.shear = (f.src ⊞ f.tgt).id := by
  have h : -f :ₒ f.src ⟶ f.tgt := by wt
  refine Arr.ext_zip (by wt) ⟨rfl,rfl⟩ fun x _ y _ => ?_
  rw [comp_apply, shear_zip, h.shear_zip, neg_apply, neg_add_cancel_left, id_zip]

@[simp, wt] theorem iso_shear (f : C.Arr) : f.shear.Iso :=
  ⟨mono_of_left_inv f.neg_shear, epi_of_right_inv f.shear_neg⟩

@[simp] theorem inv_shear (f : C.Arr) : f.shear.inv = (-f).shear :=
  f.iso_shear.inv_eq_of_right rfl f.shear_neg

theorem On.shear_inl (hf : f :ₒ X ⟶ Y) :
    f.shear ⊚ X.inl Y = X.id.pair f := by
  obtain ⟨rfl,rfl⟩ := hf
  rwₒ [Arr.shear, pair_comp, fst_inl, copair_inl]

theorem On.map_shear (hf : f :ₒ X ⟶ Y) :
    f.shear.map (X.box Y X.full ⊥) = f.graph := by
  rw [← im_inl, ← im_comp, hf.shear_inl, graph, hf.src]

theorem shear_square {g a b : C.Arr}
    (ha : a :ₒ f.src ⟶ g.src) (hb : b :ₒ f.tgt ⟶ g.tgt)
    (e : b ⊚ f = g ⊚ a) :
    (a ⊞ b) ⊚ f.shear = g.shear ⊚ (a ⊞ b) := by
  refine Arr.ext_zip (X := f.src) (Y := f.tgt) (Z := g.src ⊞ g.tgt)
    (by wt) (by wt) fun x _ y _ => ?_
  rw [comp_apply, shear_zip, ha.plus_zip hb, map_add, comp_apply, ha.plus_zip hb,
    shear_zip, ← comp_apply, e, comp_apply]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Arr
