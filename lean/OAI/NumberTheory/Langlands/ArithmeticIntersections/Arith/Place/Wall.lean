module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FrameCode

/-! # Relation between windows from an integral arrow -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
open BT

variable {R : Arith} [LMS.CompletionTheory.{0}] [R.Complete] (v : R.Place)
  {A B : Row R.B} (i : Mor A.bdl.obj B.bdl.obj) {w : PosReal}

def Follows (x : v.Wall A w) (y : v.Wall B w) : Prop :=
  (v.read x).form.Integral (v.read y).form (A.bdl.map B.bdl i)

lemma follows_at (f : BT.Frame) (x : v.Wall A f.w) (y : v.Wall B f.w) :
    v.Follows i x y ↔
      (v.readAt f x).form.Integral (v.readAt f y).form (A.bdl.map B.bdl i) :=
  (Form.integral_shift_iff ..).symm

lemma follows_code (f : BT.Frame) (x : v.Wall A f.w) (y : v.Wall B f.w) :
    v.Follows i x y ↔
      ((v.reduce f.lo f.hi).map i).push (v.wallCode f A x) ≤ v.wallCode f B y := by
  rw [← integral_grow_iff, grow_code, grow_code]
  exact v.follows_at i f x y

def reach (x : v.Wall A w) : v.Wall B w :=
  let f : BT.Frame := ⟨0,w⟩
  (v.wallCode f B).symm
    (((v.reduce f.lo f.hi).map i).push (v.wallCode f A x))

lemma reach_le (x : v.Wall A w) (y : v.Wall B w) :
    v.reach i x ≤ y ↔ v.Follows i x y := by
  rw [reach, follows_code v i ⟨0,w⟩]
  exact OrderIso.symm_apply_le _

lemma follows_reach (x : v.Wall A w) : v.Follows i x (v.reach i x) :=
  (v.reach_le ..).mp le_rfl

lemma code_reach (f : BT.Frame) (x : v.Wall A f.w) :
    v.wallCode f B (v.reach i x) =
      ((v.reduce f.lo f.hi).map i).push (v.wallCode f A x) := by
  apply eq_of_forall_ge_iff
  intro y
  obtain ⟨z,rfl⟩ := (v.wallCode f B).surjective y
  rw [OrderIso.le_iff_le, reach_le, follows_code v i f]

variable {v i} {x x' : v.Wall A w} {y y' : v.Wall B w}

lemma Follows.inf (h : v.Follows i x y) (h' : v.Follows i x' y') :
    v.Follows i (x ⊓ x') (y ⊓ y') := by
  rw [follows_code v i ⟨0,w⟩] at h h' ⊢
  rw [map_inf, map_inf]
  exact le_inf ((Mor.push_mono _ inf_le_left).trans h)
    ((Mor.push_mono _ inf_le_right).trans h')

lemma Follows.sup (h : v.Follows i x y) (h' : v.Follows i x' y') :
    v.Follows i (x ⊔ x') (y ⊔ y') := by
  rw [follows_code v i ⟨0,w⟩] at h h' ⊢
  rw [map_sup, map_sup, Mor.push_sup]
  exact sup_le_sup h h'

variable (v i)

lemma follows_pref {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ w) :
    v.Follows i (BTWin.pref 0 w a) (BTWin.pref 0 w a) := by
  let f : BT.Frame := ⟨-a,w⟩
  have h (C : Row R.B) :
      v.readAt f (BTWin.pref 0 w a) = (0 : v.Lat C.bdl) := by
    rw [← Lat.pt_inj, Lat.pt_zero, pt_readAt, BT.Frame.make, BTWin.val_val_pref _ ha ha']
    rw [show f.lo = -a from rfl, shift_shift, add_neg_cancel, shift_zero]
    rfl
  rw [follows_at v i f, h, h]
  exact (A.bdl.integral_form ..).mpr ⟨i, rfl⟩

variable {a : ℝ} {u : PosReal}

lemma read_layer (fit : Fits w a u) (x : v.Wall A w) :
    v.readAt ⟨a,u⟩ (BTWin.layer a u x) =
      v.read (x ⊓ BTWin.pref 0 w (a + u) ⊔ BTWin.pref 0 w a) := by
  rw [← Lat.pt_inj, pt_readAt, pt_read]
  apply congrArg Weight.val
  rw [BT.Frame.make, BTWin.layer, BTWin.val_val_clip]
  change BT.shift (_ ⊓ _ ⊔ _) a = x.val.val ⊓ (BTWin.pref 0 w (a + u)).val.val ⊔ _
  rw [shift_sup, shift_inf, shift_shift, neg_add_cancel, shift_zero,
    shift_shift, add_comm (u : ℝ),
    BTWin.val_val_pref _ fit.end_pos.le fit.end_le,
    BTWin.val_val_pref _ fit.nonneg fit.start_lt.le]

lemma reach_layer_le (fit : Fits w a u) (x : v.Wall A w) :
    v.reach i (BTWin.layer a u x) ≤ BTWin.layer a u (v.reach i x) := by
  rw [reach_le, follows_at v i ⟨a,u⟩, read_layer v fit, read_layer v fit]
  exact ((v.follows_reach i x).inf (v.follows_pref i fit.end_pos.le fit.end_le)).sup
    (v.follows_pref i fit.nonneg fit.start_lt.le)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
