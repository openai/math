module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP

/-!
# Action calculus
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Action
open Arr Ob

variable {R N : Sheet} [R.Ab] [N.Ab] [N.Tensor] (a : R.Action N)
    {X X' : R.Ob} {Y Y' : N.Ob} {f f' : R.Arr} {g g' : N.Arr}

attribute [wt] src_star tgt_star ob_star assoc_ob unit_ob

theorem ext_cut (X : R.Ob) {U V} (hu : U ≤ X.full) (hv : V ≤ X.full)
    (h : a.forget.cut U = a.forget.cut V) : U = V :=
  le_antisymm (Map.Reflects.le_of (by wt) hu hv h.le)
              (Map.Reflects.le_of (by wt) hv hu h.ge)

theorem ext_arr (p : f.Par f')
    (h : a.forget.arr f = a.forget.arr f') : f = f' := by
  apply (graph_inj p).mp
  apply a.ext_cut _ (On.graph_le_full p) (graph_le_full f')
  rwₒ [Map.cut_graph, Map.cut_graph, h]

theorem assoc_arr (f : R.Arr) (g h : N.Arr) :
    f ⋆[a] g ⋆[a] h = f ⋆[a] (g * h) := by
  refine a.ext_arr (by wt) ?_
  rw [arr_star, arr_star, arr_star, mul_assoc]

@[simp] theorem unit_arr (f : R.Arr) :
    f ⋆[a] 1 = f := by
  refine a.ext_arr (by wt) ?_
  rw [arr_star, mul_one]

theorem on_star (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y') :
    f ⋆[a] g :ₒ X ⋆[a] Y ⟶ X' ⋆[a] Y' := by wt

theorem par_star (hf : f.Par f') (hg : g.Par g') :
    (f ⋆[a] g).Par (f' ⋆[a] g') := by wt

theorem id_star (X : R.Ob) (Y : N.Ob) :
    (X ⋆[a] Y).id = X.id ⋆[a] Y.id := by
  refine a.ext_arr (by wt) ?_
  rwₒ [Map.arr_id, ob_star, arr_star, Map.arr_id, id_mul]

theorem comp_star_comp (m : f.tgt = f'.src) (n : g.tgt = g'.src) :
    (f' ⊚ f) ⋆[a] (g' ⊚ g) = f' ⋆[a] g' ⊚ f ⋆[a] g := by
  refine a.ext_arr (by wt) ?_
  rwₒ [Map.arr_comp, arr_star, arr_star, arr_star, Map.arr_comp, comp_mul_comp]

theorem star_eq_comp (f : R.Arr) (g : N.Arr) :
    f ⋆[a] g = f ⋆[a] g.tgt.id ⊚ f.src.id ⋆[a] g := by
  rwₒ [← comp_star_comp, comp_id, id_comp]

theorem star_eq_comp' (f : R.Arr) (g : N.Arr) :
    f ⋆[a] g = f.tgt.id ⋆[a] g ⊚ f ⋆[a] g.src.id := by
  rwₒ [← comp_star_comp, comp_id, id_comp]

@[simp] theorem zero_star (X X' : R.Ob) (g : N.Arr) :
    X.zero X' ⋆[a] g = (X ⋆[a] g.src).zero (X' ⋆[a] g.tgt) := by
  refine a.ext_arr (by wt) ?_
  rwₒ [arr_star, Map.arr_zero, Map.arr_zero, zero_mul_arr, ob_star, ob_star]

@[simp] theorem star_zero (f : R.Arr) (Y Y' : N.Ob) :
    f ⋆[a] Y.zero Y' = (f.src ⋆[a] Y).zero (f.tgt ⋆[a] Y') := by
  refine a.ext_arr (by wt) ?_
  rwₒ [arr_star, Map.arr_zero, mul_zero_arr, Map.src_arr, Map.tgt_arr, ob_star, ob_star]

@[simp] theorem neg_star (f : R.Arr) (g : N.Arr) :
    -f ⋆[a] g = -(f ⋆[a] g) := by
  refine a.ext_arr (by wt) ?_
  rwₒ [Map.arr_neg, arr_star, arr_star, Map.arr_neg, neg_mul_arr]

@[simp] theorem star_neg (f : R.Arr) (g : N.Arr) :
    f ⋆[a] -g = -(f ⋆[a] g) := by
  refine a.ext_arr (by wt) ?_
  rwₒ [Map.arr_neg, arr_star, arr_star, mul_neg_arr]

theorem add_star (p : f.Par f') (g : N.Arr) :
    (f + f') ⋆[a] g = f ⋆[a] g + f' ⋆[a] g := by
  refine a.ext_arr (by wt) ?_
  rwₒ [Map.arr_add, arr_star, arr_star, arr_star, Map.arr_add, add_mul_arr]

theorem star_add (f : R.Arr) (p : g.Par g') :
    f ⋆[a] (g + g') = f ⋆[a] g + f ⋆[a] g' := by
  refine a.ext_arr (by wt) ?_
  rwₒ [Map.arr_add, arr_star, arr_star, arr_star, mul_add_arr]

theorem sub_star (p : f.Par f') (g : N.Arr) :
    (f - f') ⋆[a] g = f ⋆[a] g - f' ⋆[a] g := by
  refine a.ext_arr (by wt) ?_
  rwₒ [Map.arr_sub, arr_star, arr_star, arr_star, Map.arr_sub, sub_mul_arr]

theorem star_sub (f : R.Arr) (p : g.Par g') :
    f ⋆[a] (g - g') = f ⋆[a] g - f ⋆[a] g' := by
  refine a.ext_arr (by wt) ?_
  rwₒ [Map.arr_sub, arr_star, arr_star, arr_star, mul_sub_arr]

theorem comp_star_id (m : f.tgt = f'.src) (Y : N.Ob) :
    (f' ⊚ f) ⋆[a] Y.id = f' ⋆[a] Y.id ⊚ f ⋆[a] Y.id := by
  rwₒ [← comp_star_comp, comp_id]

theorem id_star_comp (X : R.Ob) (n : g.tgt = g'.src) :
    X.id ⋆[a] (g' ⊚ g) = X.id ⋆[a] g' ⊚ X.id ⋆[a] g := by
  rwₒ [← comp_star_comp, comp_id]

/-- Action with fixed right factor. -/
def right (Y : N.Ob) : R.Map R where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := X ⋆[a] Y
  arr f := f ⋆[a] Y.id
  src_arr _ := by wt
  tgt_arr _ := by wt
  arr_id' _ _ := (a.id_star _ _).symm
  arr_add' _ _ p _ _ := a.add_star p _
  arr_comp' _ _ m _ _ _ := a.comp_star_id m _

instance (Y : N.Ob) : (a.right Y).Total := ⟨fun _ => trivial⟩

@[simp, wt] theorem right_ob (Y : N.Ob) (X : R.Ob) : (a.right Y).ob X = X ⋆[a] Y := rfl

@[simp] theorem right_arr (Y : N.Ob) (f : R.Arr) : (a.right Y).arr f = f ⋆[a] Y.id := rfl

def rightTrans (g : N.Arr) : (a.right g.src).Trans (a.right g.tgt) where
  dom _ := trivial
  app X := X.id ⋆[a] g
  on X := by wt
  natural' f _ _ := by rw [right_arr, right_arr, ← star_eq_comp, star_eq_comp']

@[simp] theorem rightTrans_app (g : N.Arr) (X : R.Ob) :
    (a.rightTrans g).app X = X.id ⋆[a] g := rfl

/-- Action with fixed left factor. -/
def left (X : R.Ob) : N.Map R where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := X ⋆[a] Y
  arr g := X.id ⋆[a] g
  src_arr _ := by wt
  tgt_arr _ := by wt
  arr_id' _ _ := (a.id_star _ _).symm
  arr_add' _ _ p _ _ := a.star_add _ p
  arr_comp' _ _ m _ _ _ := a.id_star_comp _ m

instance (X : R.Ob) : (a.left X).Total := ⟨fun _ => trivial⟩

@[simp, wt] theorem left_ob (X : R.Ob) (Y : N.Ob) : (a.left X).ob Y = X ⋆[a] Y := rfl

@[simp] theorem left_arr (X : R.Ob) (g : N.Arr) : (a.left X).arr g = X.id ⋆[a] g := rfl

def leftTrans (f : R.Arr) : (a.left f.src).Trans (a.left f.tgt) where
  dom _ := trivial
  app Y := f ⋆[a] Y.id
  on Y := by wt
  natural' g _ _ := by rw [left_arr, left_arr, ← star_eq_comp', star_eq_comp]

@[simp] theorem leftTrans_app (f : R.Arr) (Y : N.Ob) :
    (a.leftTrans f).app Y = f ⋆[a] Y.id := rfl

@[wt] theorem iso_star (hf : f.Iso) (hg : g.Iso) : (f ⋆[a] g).Iso := by
  rw [a.star_eq_comp]
  exact ((a.right _).iso_arr hf (by wt)).comp ((a.left _).iso_arr hg (by wt)) (by wt)

theorem inv_star (hf : f.Iso) (hg : g.Iso) : (f ⋆[a] g).inv = f.inv ⋆[a] g.inv := by
  refine (a.iso_star hf hg).inv_eq_of_left (by wt) ?_
  rwₒ [← comp_star_comp, hf.inv_comp, hg.inv_comp, src_star, id_star]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Action
