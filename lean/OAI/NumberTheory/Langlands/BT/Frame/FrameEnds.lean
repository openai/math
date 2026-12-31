module

public import OAI.NumberTheory.Langlands.BT.Frame

/-! Endpoint tests in frames. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BT.Frame

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o x y : X} {f : Frame}

theorem make_bot (f : Frame) (o : X) : f.make (o := o) ⊥ = shift o f.lo := rfl
theorem make_top (f : Frame) (o : X) : f.make (o := o) ⊤ = shift o f.hi := by
  change shift (shift o _) _ = _
  rw [shift_shift, add_comm]
  rfl

theorem make_view (f : Frame) (o x : X) :
    f.make (f.view o x) = x ⊓ shift o f.hi ⊔ shift o f.lo := by
  rw [make, view, BTWin.val_val_clip, shift_sup, shift_inf]
  rw [shift_shift, neg_add_cancel, shift_zero, shift_shift, add_comm]
  rfl

theorem make_injective (f : Frame) (o : X) : Function.Injective (f.make (o := o)) :=
  (show Function.LeftInverse (f.view o) _ from view_make).injective

theorem view_inf_of_floor (hx : shift o f.lo ≤ x) (y : X) :
    f.view o (x ⊓ y) = f.view o x ⊓ f.view o y := by
  have hx' : shift o f.lo ≤ x ⊓ shift o f.hi := le_inf hx (shift_mono_right _ f.lo_lt_hi.le)
  apply f.make_injective
  rw [make_view, make_inf, make_view, make_view, sup_of_le_left hx', ← inf_sup_assoc_of_le _ hx']
  rw [inf_inf_inf_comm, inf_idem]

theorem view_bot_iff (hx : x ≤ shift o f.hi) :
    f.view o x = ⊥ ↔ x ≤ shift o f.lo := by
  rw [← (f.make_injective o).eq_iff, make_bot, make_view, inf_of_le_left hx, sup_eq_right]

theorem view_top_iff (hx : shift o f.lo ≤ x) :
    f.view o x = ⊤ ↔ shift o f.hi ≤ x := by
  rw [← (f.make_injective o).eq_iff, make_top, make_view,
    sup_of_le_left (le_inf hx (shift_mono_right _ f.lo_lt_hi.le)), inf_eq_right]

def Icc (a b : ℝ) (h : a < b) : Frame := ⟨a, ⟨b-a, sub_pos.mpr h⟩⟩

@[simp] theorem lo_Icc (a b) (h : a < b) : (Icc a b h).lo = a := rfl

@[simp] theorem hi_Icc (a b) (h : a < b) : (Icc a b h).hi = b := by
  change a + (b-a) = b
  abel

/-- Detect narrower support from full and empty segments at the ends. -/
theorem Has.of_segments {g : Frame} (h : g.Has o x) (le : f ≤ g)
    (pre : ∀ l : Frame, l ≤ g → l.hi ≤ f.lo → l.view o x = ⊤)
    (post : ∀ l : Frame, l ≤ g → f.hi ≤ l.lo → l.view o x = ⊥) : f.Has o x := by
  have a : g.lo ≤ f.lo := le.1
  have b : f.lo ≤ f.hi := f.lo_lt_hi.le
  have c : f.hi ≤ g.hi := le.2
  constructor
  · rcases a.eq_or_lt with e|e
    · rw [← e]; exact h.1
    · have z := pre (Icc _ _ e) ⟨le_rfl, (hi_Icc ..).le.trans (b.trans c)⟩ (hi_Icc ..).le
      rw [view_top_iff (f := Icc _ _ e) h.1, hi_Icc] at z
      exact z
  · rcases c.eq_or_lt with e|e
    · rw [e]; exact h.2
    · have z := post (Icc _ _ e) ⟨a.trans b, (hi_Icc ..).le⟩ le_rfl
      rw [view_bot_iff (by rw [hi_Icc]; exact h.2)] at z
      exact z

theorem Has.view_top (h : f.Has o x) {l : Frame} (hl : l.hi ≤ f.lo) :
    l.view o x = ⊤ :=
  BTWin.clip_of_ge (by
    rw [← shift_le_iff, shift_shift, add_comm]
    exact (shift_mono_right _ hl).trans h.1)

theorem Has.view_bot (h : f.Has o x) {l : Frame} (hl : f.hi ≤ l.lo) :
    l.view o x = ⊥ := by
  have h' := h.2.trans (shift_mono_right _ hl)
  exact (view_bot_iff (h'.trans (shift_mono_right _ l.lo_lt_hi.le))).mpr h'

end OAI.NumberTheory.Langlands.BT.Frame
