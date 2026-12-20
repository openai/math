module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Term
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.WorldBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt

/-!
# Carrier basic operations

Validity of lanes/carriers, changing base level, freeze/shift on
evaluations. In particular `Carrier.pad_freeze` and `Carrier.pad_shift`
say the entire action data agree as raw grids.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Post

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {W : World T C}
  {l : Lane C} {c : Carrier C} {k : Kinds} {s t : Finset ℕ}
  {F : Face} {A : HMat ℕ}

namespace Lane

theorem Support.mono (h : l.Support k s) (le : s ⊆ t) : l.Support k t :=
  ⟨h.face.kmono le, h.offset.mono le⟩

theorem Support.shift (h : l.Support k s) (v : k.Valid s true A) :
    (l.shift A).Support k s :=
  ⟨h.face, h.offset.add v⟩

theorem Valid.support (h : l.Valid W s) : l.Support W.k s := h.toSupport

theorem Valid.mono (h : l.Valid W s) (le : W.Above s t) : l.Valid W t :=
  ⟨h.support.mono le.sub, le.has⟩

theorem Valid.shift (h : l.Valid W s) (v : W.Valid s A) : (l.shift A).Valid W s :=
  ⟨h.support.shift v, h.has⟩

theorem valid_iff : l.Valid W s ↔ W.At s l.face l.offset :=
  ⟨fun h => ⟨h.has, h.face, h.offset⟩, fun h => ⟨⟨h.face, h.valid⟩, h.axes⟩⟩

theorem Valid.point (h : l.Valid W s) : W.At s l.face l.offset := valid_iff.mp h

theorem Valid.eval (h : l.Valid W s) (e : W.Test s t F A) :
    W.At t (l.face ∪ F) (l.offset + A) := h.point.plug e

theorem Valid.freeze (h : l.Valid W s) (e : W.Test s t F A) :
    (l.freeze F A).Valid W t := valid_iff.mpr (h.eval e)

end Lane

namespace Carrier

theorem Support.mono (h : c.Support k s) (le : s ⊆ t) : c.Support k t :=
  fun i => (h i).mono le

theorem Support.shift (h : c.Support k s) (v : k.Valid s true A) :
    (c.shift A).Support k s := fun i => (h i).shift v

theorem Valid.mono (h : c.Valid W s) (le : W.Above s t) : c.Valid W t :=
  ⟨h.support.mono le.sub, le.has⟩

theorem Valid.shift (h : c.Valid W s) (v : W.Valid s A) : (c.shift A).Valid W s :=
  ⟨h.support.shift v, h.has⟩

theorem Valid.freeze (h : c.Valid W s) (e : W.Test s t F A) :
    (c.freeze F A).Valid W t :=
  ⟨fun i => ((h.lane i).freeze e).support, e.above.has⟩

@[simp] theorem valid_zero_iff : (0 : Carrier C).Valid W s ↔ W.Has s :=
  ⟨Valid.has, valid_zero⟩

@[simp] theorem valid_single : l.single.Valid W s ↔ l.Valid W s :=
  ⟨fun h => h.lane (), Lane.Valid.single⟩

@[simp] theorem valid_plus {d : Carrier C} :
    (c ⊞ d).Valid W s ↔ c.Valid W s ∧ d.Valid W s := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := (support_plus ..).mp h.support
    exact ⟨⟨u, h.has⟩, ⟨v, h.has⟩⟩
  · rintro ⟨h,g⟩
    exact h.plus g

end Carrier

namespace Lane

variable [C.Tensor] (l : Lane C) (W : World T C)

theorem grid_eq (t) :
    l.grid W t = ((W.grid t).freeze l.face l.offset).tensorLeft l.coeff := rfl

theorem grid_freeze (F A t) :
    (l.freeze F A).grid W t = (l.grid W t).freeze F A := by
  rw [grid_eq]
  have :
      ((l.face ∪ F) ∪ ·) = (fun G => l.face ∪ (F ∪ G)) :=
    funext (Finset.union_assoc _ _)
  have e :
      ((l.offset + A) + ·) = (fun B => l.offset + (A + B)) :=
    funext (add_assoc _ _)
  unfold Grid.freeze
  rw [freeze_face, freeze_offset, this, e]
  rfl

theorem grid_shift (A t) :
    (l.shift A).grid W t = (l.grid W t).shift A := by
  rw [← freeze_empty, grid_freeze]
  simp [Grid.freeze, Grid.shift]
  rfl

theorem mul_freeze (F A t u G H B D) :
    (l.freeze F A).mul W t u G H B D =
      l.mul W t u (F ∪ G) H (A + B) D := by
  simp [mul_eq, Finset.union_assoc, add_assoc]

theorem mul_shift (A t u G H B D) :
    (l.shift A).mul W t u G H B D =
      l.mul W t u G H (A + B) D := by
  simp [mul_eq, add_assoc]

theorem X_freeze (F A) :
    (l.freeze F A).X W = (l.X W).freeze F A := by
  funext _ _ _
  simp [X_eq, Finset.union_assoc, add_assoc]

theorem X_shift (A) : (l.shift A).X W = (l.X W).shift A := by
  rw [← freeze_empty, X_freeze, Ev.freeze_empty]

theorem full_freeze (F A) :
    (l.freeze F A).full W = (l.full W).freeze F A := by
  unfold full
  rw [X_freeze]
  rfl

theorem full_shift (A) : (l.shift A).full W = (l.full W).shift A := by
  rw [← freeze_empty, full_freeze, Ev.freeze_empty]

end Lane

namespace Carrier

variable [C.Tensor] (c : Carrier C) (W : World T C)

theorem grid_eq (t) :
    c.grid W t = Grid.stack c.shape (fun i => (c.lane i).grid W t) := rfl

theorem grid_freeze (F A t) :
    (c.freeze F A).grid W t = (c.grid W t).freeze F A := by
  rw [grid_eq]
  simp only [lane_freeze, Lane.grid_freeze]
  rfl

theorem grid_shift (A t) :
    (c.shift A).grid W t = (c.grid W t).shift A := by
  rw [grid_eq]
  simp only [lane_shift, Lane.grid_shift]
  rfl

theorem stack_freeze (F A) :
    (c.freeze F A).stack W = (c.stack W).freeze F A := by
  unfold stack
  simp only [lane_freeze, Lane.X_freeze]
  rfl

theorem stack_shift (A) :
    (c.shift A).stack W = (c.stack W).shift A := by
  unfold stack
  simp only [lane_shift, Lane.X_shift]
  rfl

theorem mul_freeze (F A t u G H B D) :
    (c.freeze F A).mul W t u G H B D =
      c.mul W t u (F ∪ G) H (A + B) D := by
  simp only [mul_eq, lane_freeze, Lane.mul_freeze, stack_freeze, Ev.freeze_apply,
    Finset.union_assoc, add_assoc]
  rfl

theorem mul_shift (A t u G H B D) :
    (c.shift A).mul W t u G H B D =
      c.mul W t u G H (A + B) D := by
  rw [← freeze_empty, mul_freeze, Finset.empty_union]

theorem pad_freeze (F A) :
    (c.freeze F A).pad W = (c.pad W).freeze F A := by
  change PadGrid.mk ((c.freeze F A).grid W) ((c.freeze F A).mul W) = _
  rw [funext (grid_freeze c W F A)]
  unfold PadGrid.freeze
  congr 1
  funext _ _ _ _ _ _
  exact mul_freeze ..

theorem pad_shift (A) :
    (c.shift A).pad W = (c.pad W).shift A := by
  change PadGrid.mk ((c.shift A).grid W) ((c.shift A).mul W) = _
  rw [funext (grid_shift c W A)]
  unfold PadGrid.shift
  congr 1
  funext _ _ _ _ _ _
  exact mul_shift ..

theorem X_freeze (F A) :
    (c.freeze F A).X W = (c.X W).freeze F A := by
  unfold X
  rw [stack_freeze]
  rfl

theorem full_freeze (F A) :
    (c.freeze F A).full W = (c.full W).freeze F A := by
  unfold full
  rw [X_freeze]
  rfl

theorem inc_freeze (i : c.idx) (F A) :
    (c.freeze F A).inc W i = (c.inc W i).freeze F A := by
  unfold inc
  rw [stack_freeze]
  rfl

theorem pr_freeze (i : c.idx) (F A) :
    (c.freeze F A).pr W i = (c.pr W i).freeze F A := by
  unfold pr
  rw [stack_freeze]
  rfl

theorem piece_freeze (S : Set c.idx) (F A) :
    (c.freeze F A).piece W S = (c.piece W S).freeze F A := by
  unfold piece
  simp only [stack_freeze, lane_freeze, Lane.full_freeze]
  rfl

theorem X_shift (A) :
    (c.shift A).X W = (c.X W).shift A := by
  unfold X
  rw [stack_shift]
  rfl

theorem full_shift (A) :
    (c.shift A).full W = (c.full W).shift A := by
  unfold full
  rw [X_shift]
  rfl

theorem inc_shift (i : c.idx) (A) :
    (c.shift A).inc W i = (c.inc W i).shift A := by
  unfold inc
  rw [stack_shift]
  rfl

theorem pr_shift (i : c.idx) (A) :
    (c.shift A).pr W i = (c.pr W i).shift A := by
  unfold pr
  rw [stack_shift]
  rfl

theorem piece_shift (S : Set c.idx) (A) :
    (c.shift A).piece W S = (c.piece W S).shift A := by
  unfold piece
  simp only [stack_shift, lane_shift, Lane.full_shift]
  rfl

variable (i : c.idx) (t : Finset ℕ) (F : Face) (A : HMat ℕ)

theorem full_apply : c.full W t F A = (c.X W t F A).full := rfl

@[simp] theorem full_single (l : Lane C) : l.single.full W = l.full W := rfl

theorem inc_apply : c.inc W i t F A = (c.stack W t F A).inc i := rfl

theorem pr_apply : c.pr W i t F A = (c.stack W t F A).pr i := rfl

theorem piece_le_full (S : Set c.idx) : c.piece W S t F A ≤ (c.X W t F A).full :=
  c.piece_le W S t F A

theorem inc_on : c.inc W i t F A :ₒ (c.lane i).X W t F A ⟶ c.X W t F A :=
  (c.stack W t F A).inc_on i

theorem pr_on : c.pr W i t F A :ₒ c.X W t F A ⟶ (c.lane i).X W t F A :=
  (c.stack W t F A).pr_on i

theorem mono_inc : (c.inc W i t F A).Mono :=
  (c.stack W t F A).mono_inc i

theorem epi_pr : (c.pr W i t F A).Epi :=
  (c.stack W t F A).epi_pr i

end Carrier

variable [C.Tensor]

theorem Lane.full_apply (l : Lane C) (W : World T C) (t F A) :
    l.full W t F A = (l.X W t F A).full := rfl


/-! Optional `wt` typing metadata (open scoped ...Post.Typing). -/

namespace Typing

open Carrier

theorem X_single_apply (l : Lane C) (W : World T C) (t F A) :
    l.single.X W t F A = l.X W t F A := rfl

theorem X_zero_apply (W : World T C) (t F A) :
    (0 : Carrier C).X W t F A = 0 := rfl

omit [C.Tensor] in
theorem lane_plus_l (c d : Carrier C) (i : c.idx) :
    (c ⊞ d).lane (.inl i) = c.lane i := rfl

omit [C.Tensor] in
theorem lane_plus_r (c d : Carrier C) (i : d.idx) :
    (c ⊞ d).lane (.inr i) = d.lane i := rfl

attribute [scoped wt]
  Lane.grid_X grid_X Carrier.stack_part Carrier.stack_total
  X_single_apply X_zero_apply X_plus lane_plus_l lane_plus_r
  Lane.full_apply full_apply inc_apply pr_apply mono_inc epi_pr piece_le_full

variable {d : Carrier C} {f : Ev C.Arr} {u : Ev C.Cut}

theorem mat (hf : Mat W s c d f) {t F A} (h : W.Test s t F A) :
    f t F A :ₒ c.X W t F A ⟶ d.X W t F A := hf.on h

theorem term (hu : Term W s c u) {t F A} (h : W.Test s t F A) :
    u t F A ≤ (c.X W t F A).full := hu.le h

attribute [scoped wt_fwd] mat term

end Typing

end OAI.NumberTheory.BSD.RADCOM.C05.Post
