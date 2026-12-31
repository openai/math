module

public import OAI.NumberTheory.Langlands.BTWin.Window
public import OAI.NumberTheory.Langlands.BTBasic

/-!
# Frame a shifted positive window
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BT

/-- Support bounds of positive width. -/
structure Frame where
  lo : ℝ
  w : PosReal

namespace Frame

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o x y : X}
variable {f g : Frame}

def hi (f : Frame) : ℝ := f.lo + f.w

instance : Preorder Frame :=
  Preorder.lift (fun f => (OrderDual.toDual f.lo, f.hi))

theorem lo_lt_hi (f : Frame) : f.lo < f.hi := lt_add_of_pos_right _ f.w.property

theorem fits (h : f ≤ g) : Fits g.w (f.lo - g.lo) f.w :=
  ⟨sub_nonneg.mpr h.1, by
    have h' : f.lo + f.w ≤ g.lo + g.w := h.2
    linarith⟩

def symmetric (a : ℝ) : Frame :=
  ⟨-(|a|+1), ⟨2 * (|a|+1), mul_pos (by norm_num) (by positivity)⟩⟩

@[simp] theorem lo_symmetric (a : ℝ) : (symmetric a).lo = -(|a|+1) := rfl
@[simp] theorem hi_symmetric (a : ℝ) : (symmetric a).hi = |a|+1 := by
  change -_ + 2* _ = _
  ring

instance : Nonempty Frame := ⟨symmetric 0⟩

open Filter


theorem exists_lo_hi (a b : ℝ) : ∃ f : Frame, f.lo ≤ a ∧ b ≤ f.hi := by
  let t := max (-a) b
  use symmetric t
  rw [lo_symmetric, hi_symmetric]
  constructor <;> linarith [le_abs_self t, show -a ≤ t from le_max_left ..,
    show b ≤ t from le_max_right ..]

instance : IsDirectedOrder Frame := by
  constructor
  intro f g
  obtain ⟨h, hlo, hhi⟩ := exists_lo_hi (min f.lo g.lo) (max f.hi g.hi)
  rw [le_min_iff] at hlo
  rw [max_le_iff] at hhi
  exact ⟨h, ⟨hlo.1,hhi.1⟩, hlo.2,hhi.2⟩

theorem eventually_lo_hi (a b : ℝ) :
    ∀ᶠ f : Frame in atTop, f.lo ≤ a ∧ b ≤ f.hi := by
  obtain ⟨f,h⟩ := exists_lo_hi a b
  exact (eventually_ge_atTop f).mono fun _ hg => ⟨le_trans hg.1 h.1, h.2.trans hg.2⟩

def Has (f : Frame) (o x : X) : Prop := shift o f.lo ≤ x ∧ x ≤ shift o f.hi

theorem Has.mono (hx : f.Has o x) (h : f ≤ g) : g.Has o x :=
  ⟨(shift_mono_right _ h.1).trans hx.1, hx.2.trans (shift_mono_right _ h.2)⟩

theorem Has.bound (hx : f.Has o x) : IsScalarBound o x :=
  ⟨max (-f.lo) f.hi,
    (shift_mono_right _ (neg_le.mpr (le_max_left ..))).trans hx.1,
    hx.2.trans (shift_mono_right _ (le_max_right ..))⟩

theorem eventually_has (hx : IsScalarBound o x) :
    ∀ᶠ f : Frame in atTop, f.Has o x := by
  obtain ⟨a, hx⟩ := hx
  exact (eventually_lo_hi (-a) a).mono fun _ h =>
    ⟨(shift_mono_right _ h.1).trans hx.1, hx.2.trans (shift_mono_right _ h.2)⟩

def view (f : Frame) (o x : X) : BTWin o f.w := BTWin.clip o f.w (shift x (-f.lo))

def make (f : Frame) (u : BTWin o f.w) : X := shift u.val.val f.lo

@[simp] theorem view_make (u : BTWin o f.w) : f.view o (f.make u) = u := by
  simp only [view, make, shift_shift, add_neg_cancel, shift_zero, BTWin.clip_val_val]

theorem has_make (u : BTWin o f.w) : f.Has o (f.make u) := by
  refine ⟨shift_mono u.val.lower le_rfl, ?_⟩
  unfold hi
  rw [add_comm, ← shift_shift]
  exact shift_mono u.val.upper le_rfl

theorem Has.low (hx : f.Has o x) : o ≤ shift x (-f.lo) := shift_le_iff.mp hx.1
theorem Has.high (hx : f.Has o x) : shift x (-f.lo) ≤ shift o f.w := by
  rw [shift_le_iff, neg_neg, shift_shift, add_comm]
  exact hx.2

theorem Has.val_view (hx : f.Has o x) : (f.view o x).val.val = shift x (-f.lo) :=
  BTWin.val_val_clip_of_mem hx.low hx.high

theorem Has.make_view (hx : f.Has o x) : f.make (f.view o x) = x := by
  simp only [make, hx.val_view, shift_shift, neg_add_cancel, shift_zero]

theorem view_layer (h : f ≤ g) (o x : X) :
    BTWin.layer (f.lo - g.lo) f.w (g.view o x) = f.view o x := by
  rw [view, BTWin.layer_clip (fits h), shift_shift]
  rw [show -g.lo + -(f.lo - g.lo) = -f.lo by ring]
  rfl

theorem make_le_make {u v : BTWin o f.w} : f.make u ≤ f.make v ↔ u ≤ v :=
  shift_le_shift_iff

theorem make_inf (u v : BTWin o f.w) : f.make (u ⊓ v) = f.make u ⊓ f.make v :=
  shift_inf ..
theorem make_sup (u v : BTWin o f.w) : f.make (u ⊔ v) = f.make u ⊔ f.make v :=
  shift_sup ..

theorem monotone_view (f : Frame) (o : X) : Monotone (f.view o) :=
  (BTWin.monotone_clip ..).comp (shift_mono_left _)

theorem Has.le_iff (hx : f.Has o x) (hy : f.Has o y) :
    x ≤ y ↔ f.view o x ≤ f.view o y := by rw [← make_le_make, hx.make_view, hy.make_view]

theorem Has.view_inf (hx : f.Has o x) (hy : f.Has o y) :
    f.view o (x ⊓ y) = f.view o x ⊓ f.view o y := by
  nth_rw 1 [← hx.make_view, ← hy.make_view, ← make_inf, view_make]

theorem Has.view_sup (hx : f.Has o x) (hy : f.Has o y) :
    f.view o (x ⊔ y) = f.view o x ⊔ f.view o y := by
  nth_rw 1 [← hx.make_view, ← hy.make_view, ← make_sup, view_make]

theorem rk_make (u : BTWin o f.w) :
    rk (f.make u) - rk o = f.w * rk u + BT.mass X * f.lo := by
  rw [make, rk_shift, BTWin.len_eq]
  ring

theorem gap_make (u v : BTWin o f.w) :
    gap (f.make u) (f.make v) = f.w * gap u v := by
  rw [gap, ← make_inf, gap]
  linarith [rk_make u, rk_make (u ⊓ v)]

def move (f : Frame) (s : ℝ) : Frame := ⟨f.lo+s, f.w⟩

theorem make_move (s : ℝ) (u : BTWin o f.w) :
    (f.move s).make u = shift (f.make u) s := (shift_shift ..).symm

theorem view_move (s : ℝ) (x : X) :
    (f.move s).view o (shift x s) = f.view o x := by
  rw [view, shift_shift, show s + -(f.move s).lo = -f.lo by change s + -(f.lo+s) = _; ring]
  rfl

theorem Has.move (hx : f.Has o x) (s : ℝ) : (f.move s).Has o (shift x s) := by
  rw [← hx.make_view, ← make_move]
  exact has_make _

theorem has_shift (o : X) {a : ℝ} (hl : f.lo ≤ a) (hh : a ≤ f.hi) : f.Has o (shift o a) :=
  ⟨shift_mono_right _ hl, shift_mono_right _ hh⟩

theorem view_shift (f : Frame) (o : X) (a : ℝ) :
    f.view o (shift o a) = BTWin.pref o f.w (a - f.lo) := by
  rw [view, shift_shift]
  rfl

theorem make_pref (o : X) {a : ℝ} (hl : f.lo ≤ a) (hh : a ≤ f.hi) :
    f.make (BTWin.pref o f.w (a - f.lo)) = shift o a := by
  rw [← view_shift, (has_shift o hl hh).make_view]

theorem Has.inf (hx : f.Has o x) (hy : f.Has o y) : f.Has o (x ⊓ y) :=
  ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

theorem Has.sup (hx : f.Has o x) (hy : f.Has o y) : f.Has o (x ⊔ y) :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
