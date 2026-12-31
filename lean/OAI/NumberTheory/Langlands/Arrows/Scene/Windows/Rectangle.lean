module

public import OAI.NumberTheory.Langlands.HorizontalCategory
public import OAI.NumberTheory.Langlands.BTWin.Window
public import OAI.NumberTheory.Langlands.Mor.Regular

/-!
# Rectangles from horizontal arrows

A horizontal arrow has range and kernel at every width. On taking
a layer, the range can only grow (compared with the corresponding
range for the narrower width), and the kernel can only shrink.
In particular for a regular arrow, both are rectangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows

open scoped Ac

variable {C : Ac.{0}} {S : Scene C} (W : S.Windows) {X Y : C}

/-! ## Identification with normalized windows -/

section
variable (w : PosReal)

theorem read_le_pos (u : Sb (W.dual w X)) : W.read w u ≤ S.anchor X w := by
  simpa only [max_eq_right w.property.le] using W.read_le _ u

/-- Identification with a normalized BT window. -/
def grade : Sb (W.dual w X) ≃o BTWin (0 : S.P X) w where
  toFun u := ⟨⟨_, W.read_nonneg w u, W.read_le_pos w u⟩⟩
  invFun x := W.write w x.val.val
  left_inv u := W.write_read w u
  right_inv x := BTWin.ext (W.read_write w x.val.lower (by
    rw [max_eq_right w.property.le]
    exact x.val.upper))
  map_rel_iff' := W.read_le_read w

@[simp] theorem val_grade (u : Sb (W.dual w X)) :
    (W.grade w u).val.val = W.read w u := rfl

@[simp] theorem read_grade_symm (x : BTWin (0 : S.P X) w) :
    W.read w ((W.grade w).symm x) = x.val.val := by
  rw [← W.val_grade, OrderIso.apply_symm_apply]

theorem grade_rk (u : Sb (W.dual w X)) :
    w.val * rk (W.grade w u) = (len W.D).sb u := by
  rw [BTWin.len_eq, S.rk_zero X, sub_zero, W.val_grade, W.sb_eq_rk]

end

/-! ## Horizontal ranges and kernels -/

section
variable {w v : PosReal}

theorem layer_zero_grade (h : v.val ≤ w.val) (u : Sb (W.dual w X)) :
    BTWin.layer 0 v (W.grade w u) = W.grade v (W.trim v w 0 u) := by
  apply BTWin.ext
  rw [BTWin.layer, BTWin.val_val_clip, val_grade, val_grade, neg_zero, shift_zero,
    W.read_trim (.rise h), shift_zero, max_eq_right v.property.le]
  apply sup_eq_left.mpr
  exact le_inf (W.read_nonneg _ u)
    ((shift_zero _).ge.trans (shift_mono le_rfl v.property.le))

theorem layer_end_grade (h : v.val ≤ w.val) (u : Sb (W.dual w X)) :
    BTWin.layer (w.val - v.val) v (W.grade w u) =
      W.grade v (W.drop w v (w.val - v.val) u) := by
  have s : Step w v (w.val - v.val) := by
    simpa only [max_eq_right w.property.le, max_eq_right v.property.le] using Step.fall h
  have hle : BT.shift (W.read w u) (-(w.val - v.val)) ≤ BT.shift 0 v.val := by
    refine (shift_mono (W.read_le_pos w u) le_rfl).trans ?_
    rw [anchor, shift_shift, neg_sub, add_sub_cancel]
  apply BTWin.ext
  rw [BTWin.layer, BTWin.val_val_clip, val_grade, val_grade, W.read_drop s,
    inf_eq_left.mpr hle]

variable {a : ℝ}

theorem range_le_layer (h : Fits w a v) (f : Mor (W.inc X) (W.inc Y)) :
    W.grade v ((W.eval v).map f).range ≤
      BTWin.layer a v (W.grade w ((W.eval w).map f).range) := by
  have hend : Fits w (w.val - v.val) v :=
    ⟨sub_nonneg.mpr h.width_le, (sub_add_cancel ..).le⟩
  have : BTWin.layer (w.val - v.val) v (W.grade w ((W.eval w).map f).range) =
      W.grade v ((W.eval v).map f).range := by
    rw [W.layer_end_grade h.width_le]
    congr 1
    simpa only [max_eq_right w.property.le, max_eq_right v.property.le]
      using W.drop_range h.width_le f
  rw [← this]
  exact (BTWin.system (0 : S.P Y)).layer_anti h hend (le_sub_iff_add_le.mpr h.end_le) _

theorem layer_le_ker (h : Fits w a v) (f : Mor (W.inc X) (W.inc Y)) :
    BTWin.layer a v (W.grade w ((W.eval w).map f).ker) ≤
      W.grade v ((W.eval v).map f).ker := by
  rw [← W.trim_ker h.width_le f, ← W.layer_zero_grade h.width_le]
  exact (BTWin.system (0 : S.P X)).layer_anti (.start h.width_le) h h.nonneg _

/-- A family which is both a range and a kernel gives a rectangle. -/
theorem rect_both {Z : C} (u : ∀ w : PosReal, Sb (W.dual w Y))
    (f : Mor (W.inc X) (W.inc Y)) (g : Mor (W.inc Y) (W.inc Z))
    (hf : ∀ w, u w = ((W.eval w).map f).range)
    (hg : ∀ w, u w = ((W.eval w).map g).ker) :
    (BTWin.system (0 : S.P Y)).Rect fun w => W.grade w (u w) := by
  intro w a v h
  dsimp only
  apply le_antisymm
  · rw [hg w, hg v]; exact W.layer_le_ker h g
  · rw [hf w, hf v]; exact W.range_le_layer h f

section
variable {D : Ac} [Abel D] {A B : D} (f : Mor A B) (g : Mor B A)

private theorem range_eq (h : f ≫ₐ g ≫ₐ f = f) :
    f.range = (aid B - g ≫ₐ f).ker := by
  ext y
  simp only [Mor.mem_range, Mor.mem_ker, Mor.sub_apply, Mor.aid_apply, sub_eq_zero]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← Mor.seq_apply, h]
  · intro hy; exact ⟨g y, by rw [← Mor.seq_apply]; exact hy.symm⟩

private theorem ker_eq (h : f ≫ₐ g ≫ₐ f = f) :
    f.ker = (aid A - f ≫ₐ g).range := by
  ext x
  simp only [Mor.mem_range, Mor.mem_ker, Mor.sub_apply, Mor.aid_apply]
  constructor
  · intro hx; exact ⟨x, by simp [hx]⟩
  · rintro ⟨y, rfl⟩
    rw [Mor.map_sub, ← Mor.seq_apply, Mor.seq_assoc, h, sub_self]

end

theorem rect_range {f : Mor (W.inc X) (W.inc Y)} (hf : f.Regular) :
    (BTWin.system (0 : S.P Y)).Rect fun w => W.grade w ((W.eval w).map f).range := by
  obtain ⟨g, h⟩ := hf
  refine W.rect_both (Y := Y) (fun w => ((W.eval w).map f).range)
    f (aid _ - g ≫ₐ f) (fun _ => rfl) fun w => ?_
  rw [AF.map_sub, AF.map_aid, AF.map_seq]
  apply range_eq
  rw [← AF.map_seq, ← AF.map_seq, h]

theorem rect_ker {f : Mor (W.inc X) (W.inc Y)} (hf : f.Regular) :
    (BTWin.system (0 : S.P X)).Rect fun w => W.grade w ((W.eval w).map f).ker := by
  obtain ⟨g, h⟩ := hf
  refine W.rect_both (fun w => ((W.eval w).map f).ker)
    (aid _ - f ≫ₐ g) f (fun w => ?_) (fun _ => rfl)
  rw [AF.map_sub, AF.map_aid, AF.map_seq]
  apply ker_eq
  rw [← AF.map_seq, ← AF.map_seq, h]

end

end OAI.NumberTheory.Langlands.Arrows.Scene.Windows
