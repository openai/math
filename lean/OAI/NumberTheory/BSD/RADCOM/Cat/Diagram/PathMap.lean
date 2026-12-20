module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Paths

/-!
# Paths under operations on tables
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Ob Arr

variable {C D : Sheet} {N : Net} {i j : N.V} {X Y : C.Table N}

@[wt] theorem Valid.src_path (hx : X.Valid) (p : N.Path i j) : (X.path p).src = X.obj i :=
  (hx.on_path p).src

@[wt] theorem Valid.tgt_path (hx : X.Valid) (p : N.Path i j) : (X.path p).tgt = X.obj j :=
  (hx.on_path p).tgt

theorem path_plus (hx : X.Valid) (hy : Y.Valid) (p : N.Path i j) :
    (X ⊞ Y).path p = X.path p ⊞ Y.path p := by
  induction p with
  | edge e => simp
  | id i => simp
  | zero i j => simp
  | comp p q hp hq => rwₒ [path, path, path, hp, hq, plus_comp_plus]

theorem Models.plus {r} (hX : X.Models r) (hY : Y.Models r) (hx : X.Valid) (hy : Y.Valid) :
    (X ⊞ Y).Models r := by
  unfold Models at *
  rw [path_plus hx hy, path_plus hx hy, hX, hY]

theorem path_tableOn (F : C.Map D) (hx : X.Valid) (dom : ∀ i, F.Dom (X.obj i)) (p : N.Path i j) :
    (F.table X).path p = F.arr (X.path p) := by
  induction p with
  | edge e => simp
  | id i => rw [path, path, F.arr_id (dom _), F.obj_table]
  | zero i j => rw [path, path, F.arr_zero (dom _) (dom _), F.obj_table, F.obj_table]
  | comp p q hp hq => rwₒ [path, path, hp, hq, F.arr_comp]

theorem path_table (F : C.Map D) [F.Total] (hx : X.Valid) (p : N.Path i j) :
    (F.table X).path p = F.arr (X.path p) :=
  path_tableOn F hx (fun _ ↦ F.dom_all _) p

theorem Models.map (F : C.Map D) [F.Total] {r} (h : X.Models r) (hx : X.Valid) :
    (F.table X).Models r := by
  unfold Models at *
  rw [path_table F hx, path_table F hx, h]

theorem Models.of_map (F : C.Map D) [F.Total] [F.Faithful] {r}
    (h : (F.table X).Models r) (hx : X.Valid) : X.Models r := by
  unfold Models at *
  rw [path_table F hx, path_table F hx] at h
  exact Map.Faithful.inj (by wt) (by wt) (by wt) h

theorem models_zero (r : N.Rel) : (0 : C.Table N).Models r := by
  have hx : (0 : C.Table N).Valid := valid_zero
  refine Arr.ext (by wt) (by wt) fun x ↦ ?_
  have h (p : N.Path r.src r.tgt) : (0 : C.Table N).path p x = 0 := by
    simpa only [hx.tgt_path, obj_zero, full_zero, Cut.mem_bot] using
      ((0 : C.Table N).path p).apply_mem x
  rw [h, h]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
