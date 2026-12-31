module

public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.NumberTheory.Langlands.GradingBasic
public import OAI.NumberTheory.Langlands.RankedInterval
import Mathlib.Tactic.Linarith

/-!
# BT windows

Provides the standard instance of a graded system (Paper 7 `lem:smooth`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

/-- The window lattice at basepoint `o` of width `w`, with rank normalized by `w`. -/
abbrev BTWin (o : X) (w : PosReal) :=
  Weight w⁻¹ (RankIcc (show o ≤ shift o w from
    (shift_zero o).symm.trans_le (shift_mono le_rfl w.property.le)))

namespace BTWin

/-- Clip to a window. -/
def clip (o : X) (w : PosReal) (x : X) : BTWin o w := ⟨RankIcc.cut _ x⟩

@[simp] theorem val_val_clip (o : X) (w : PosReal) (x : X) :
    (clip o w x).val.val = x ⊓ shift o w ⊔ o := rfl

variable {o : X} {w v : PosReal} {a : ℝ}

theorem ext {x y : BTWin o w} (h : x.val.val = y.val.val) : x = y :=
  Weight.ext (RankIcc.val_injective h)

@[simp] theorem clip_val_val (x : BTWin o w) : clip o w x.val.val = x :=
  Weight.ext (RankIcc.cut_val ..)

theorem monotone_clip (o : X) (w : PosReal) : Monotone (clip o w) :=
  fun _ _ h => RankIcc.cut_mono _ h

theorem le_def {x y : BTWin o w} : x ≤ y ↔ x.val.val ≤ y.val.val := Iff.rfl

theorem val_val_clip_of_mem {x : X} (hx : o ≤ x) (hx' : x ≤ shift o w) :
    (clip o w x).val.val = x := by
  rw [val_val_clip, inf_eq_left.mpr hx', sup_eq_left.mpr hx]

theorem clip_of_ge {x : X} (hx : shift o w ≤ x) : clip o w x = ⊤ :=
  top_unique ((clip_val_val (⊤ : BTWin o w)).ge.trans (monotone_clip _ _ hx))

theorem len_eq (x : BTWin o w) :
    w.val * rk x = rk x.val.val - rk o := by
  rw [Weight.rk_def, Positive.coe_inv, mul_inv_cancel_left₀ w.property.ne', RankIcc.rk_eq]

/-- Prefix through a depth (clamped). -/
def pref (o : X) (w : PosReal) (t : ℝ) : BTWin o w := clip o w (shift o t)

theorem val_val_pref (o : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ w) :
    (pref o w t).val.val = shift o t :=
  val_val_clip_of_mem ((shift_zero o).symm.trans_le (shift_mono le_rfl ht))
    (shift_mono le_rfl ht')

/-- Grade on a layer with offset `a`. -/
def layer (a : ℝ) (v : PosReal) (x : BTWin o w) : BTWin o v :=
  clip o v (shift x.val.val (-a))

private def shiftIso (t : ℝ) : X ≃o X where
  toFun x := shift x t
  invFun x := shift x (-t)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by
    refine ⟨fun h => ?_, fun h => shift_mono h le_rfl⟩
    change shift _ _ ≤ shift _ _ at h
    simpa using shift_mono h (le_refl (-t))

private theorem shift_inf (x y : X) (t : ℝ) :
    shift (x ⊓ y) t = shift x t ⊓ shift y t :=
  (shiftIso t).map_inf x y

private theorem shift_sup (x y : X) (t : ℝ) :
    shift (x ⊔ y) t = shift x t ⊔ shift y t :=
  (shiftIso t).map_sup x y

theorem layer_clip (h : Fits w a v) (x : X) :
    layer a v (clip o w x) = clip o v (shift x (-a)) := by
  apply ext
  have h₁ : shift o (-a) ≤ o := by
    simpa using shift_mono (le_refl o) (neg_nonpos.mpr h.nonneg)
  have h₂ : shift o (-a) ≤ shift o v :=
    shift_mono le_rfl ((neg_nonpos.mpr h.nonneg).trans v.property.le)
  have h₃ : shift o v ≤ shift o (w.val + -a) :=
    shift_mono le_rfl (by linarith [h.end_le])
  rw [layer, val_val_clip, val_val_clip, val_val_clip, shift_sup, shift_inf, shift_shift,
    sup_comm _ (shift o _), sup_inf_assoc_of_le _ h₂, inf_assoc,
    inf_eq_right.mpr h₃, sup_comm (shift o _), sup_assoc, sup_eq_right.mpr h₁]

private theorem len_layer_raw (x : BTWin o w) :
    v.val * rk (layer a v x) =
      rk (x.val.val ⊓ shift o (a + v.val)) - rk (x.val.val ⊓ shift o a) := by
  have hval : shift (layer a v x).val.val a =
      x.val.val ⊓ shift o (a + v.val) ⊔ shift o a := by
    rw [layer, val_val_clip, shift_sup, shift_inf, shift_shift, neg_add_cancel, shift_zero,
      shift_shift, add_comm (v : ℝ)]
  have ha : shift o a ≤ shift o (a + v.val) :=
    shift_mono le_rfl (le_add_of_nonneg_right v.property.le)
  have hmod := rk_sup_add_rk_inf (x.val.val ⊓ shift o (a + v.val)) (shift o a)
  rw [← hval, rk_shift, inf_assoc, inf_eq_right.mpr ha, rk_shift o a] at hmod
  rw [len_eq]
  linarith

/-- BT windows as a graded system. -/
@[reducible] def system [RankCC X] (o : X) : GradeSys where
  win w := ⟨BTWin o w⟩
  mass := BT.mass X
  rk_top w := by
    change rk (⊤ : BTWin o w) = BT.mass X
    apply mul_left_cancel₀ w.property.ne'
    rw [len_eq, Weight.val_top, RankIcc.val_top, rk_shift]
    linarith
  pref := pref o
  pref_mono w := fun _ _ h => monotone_clip o w (shift_mono le_rfl h)
  pref_zero w := ext (by
    rw [val_val_pref _ (le_refl 0) w.property.le, shift_zero]; rfl)
  pref_full w := clip_of_ge le_rfl
  layer := layer
  layer_top {w a v} h := clip_of_ge (by
    change shift o v ≤ shift (shift o w) (-a)
    rw [shift_shift]
    exact shift_mono le_rfl (by linarith [h.end_le]))
  layer_mono _ := fun _ _ h => monotone_clip _ _ (shift_mono (le_def.mp h) le_rfl)
  layer_refl {w} x := by rw [layer, neg_zero, shift_zero, clip_val_val]
  layer_layer {w a v b u} _ h' x := by
    change layer b u (clip o v (shift x.val.val (-a))) = _
    rw [layer_clip h', shift_shift, ← neg_add]
    rfl
  layer_anti _ _ hab _ := monotone_clip _ _ (shift_mono le_rfl (neg_le_neg hab))
  len_layer {w a v} h x := by
    rw [len_layer_raw, mul_sub, len_eq, len_eq]
    simp only [Weight.val_inf, RankIcc.val_inf, val_val_pref _ h.end_pos.le h.end_le,
      val_val_pref _ h.nonneg h.start_lt.le]
    rw [sub_sub_sub_cancel_right]

end BTWin

end OAI.NumberTheory.Langlands
