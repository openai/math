module

public import OAI.Geometry.PlaneColoring.Angular.GapOperations

/-! Angles and gap codes in an ambient frame. -/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD
open Set

theorem diff_valid (g : GI) (a b : Ang) : (diff g a b).valid :=
  valid_gapI _

theorem diff_swap (g : GI) (a b : Ang) : diff g b a = (diff g a b).flip := by
  rw [diff, gap_swap, Frame.sgn_neg, gapI_neg]; rfl

theorem diff_self (g : GI) (a : Ang) : diff g a a = 0 := by
  rw [diff, gap_self, Frame.sgn_zero]; rfl

theorem diff_frame (g : GI) (a b : Ang) :
    diff g a b = gapI (gap (g.frame.sgn a) (g.frame.sgn b)) := by
  rw [gap_sgn]; rfl

theorem diff_zero (g : GI) (a b : Ang) :
    diff g a b = 0 ↔ b = a := by
  rw [diff_frame, ← show gapI 0 = 0 from rfl, gapI_injective.eq_iff, gap_eq_zero,
      (Function.Involutive.injective g.frame.sgn_sgn).eq_iff]

theorem diff_reflect (g h : GI) (a b : Ang) :
    reflectGap (g.rev ^^ h.rev) (diff h a b) = diff g a b := by
  cases hg : g.rev <;> cases hh : h.rev <;>
    simp [reflectGap, diff, Frame.sgn, hg, hh, ← gapI_neg]

theorem diff_shift (g : GI) (a b : Ang) {i : SlotId} (hi : i.valid) :
    diff g a (shift g b i) = shiftGap (diff g a b) i := by
  have shift_code (d : Gap) : gapI (d + 2*((i.toNat : ℤ) : Gap)) = shiftGap (gapI d) i := by
    revert i d; decide
  rw [diff_frame, shift, Frame.sgn_add, Frame.sgn_sgn,
      ← Int.cast_natCast (R := Ang), gap_add_intCast, shift_code, ← diff_frame]

/-- Advance `x` in the ambient frame. -/
def go (g : GI) (a : Ang) (x : ℝ) : Ang :=
  a + g.frame.sgn (x : Ang)

theorem go_zero (g : GI) (a : Ang) : go g a 0 = a := by simp [go]

theorem go_one (g : GI) (a : Ang) : go g a 1 = shift g a 1 := by simp [go, shift, coe_one]

theorem go_six (g : GI) (a : Ang) : go g a 6 = a := by
  rw [go, AddCircle.coe_period, Frame.sgn_zero, add_zero]

theorem go_add (g : GI) (a : Ang) (x y : ℝ) :
    go g a (x + y) = go g (go g a x) y := by
  rw [go, AddCircle.coe_add, Frame.sgn_add, ← add_assoc]; rfl

theorem go_shift (g : GI) (a : Ang) (i : SlotId) (x : ℝ) :
    go g (shift g a i) x = shift g (go g a x) i :=
  add_right_comm ..

theorem go_eq (g : GI) (a b : Ang) (x : ℝ) :
    b = go g a x ↔ g.frame.sgn b = g.frame.sgn a + (x : Ang) := by
  simpa only [go, Frame.sgn_add, Frame.sgn_sgn] using
    ((Function.Involutive.injective g.frame.sgn_sgn).eq_iff (a := b) (b := go g a x)).symm

theorem go_exists (g : GI) (a b : Ang) :
    ∃ x ∈ Ico (0 : ℝ) 6, b = go g a x := by
  simp only [go_eq]
  exact exists_gap_lift ..

theorem diff_one (g : GI) (a b : Ang) :
    diff g a b = 1 ↔ ∃ x ∈ Ioo (0 : ℝ) 1, b = go g a x := by
  rw [diff_frame, ← show gapI 1 = 1 from rfl, gapI_injective.eq_iff, gap_eq_one]
  simp only [go_eq]

theorem diff_exact (g : GI) (a b : Ang) {i : SlotId} (hi : i.valid) :
    diff g a b = exactGap i ↔ b = shift g a i := by
  have : exactGap i = gapI (2*((i.toNat : ℤ) : Gap)) := by revert i; decide
  rw [diff_frame, this, gapI_injective.eq_iff, gap_eq_even, Int.cast_natCast]
  exact (go_eq g a b i.toNat).symm

theorem diff_open (g : GI) (a b : Ang) {i : SlotId} (hi : i.valid) :
    diff g a b = openGap i ↔ ∃ x ∈ Ioo (0 : ℝ) 1, b = go g (shift g a i) x := by
  have : openGap i = gapI (2*((i.toNat : ℤ) : Gap)+1) := by revert i; decide
  rw [diff_frame, this, gapI_injective.eq_iff, gap_eq_odd]
  simp only [go_eq, shift, Frame.sgn_add, Frame.sgn_sgn, Int.cast_natCast]

theorem gap_cases (d : GapI) (hd : d.valid) :
    ∃ i : SlotId, i.valid ∧ (d = exactGap i ∨ d = openGap i) := by
  refine ⟨sextant d, ?_⟩
  revert d; decide

theorem exists_diff (g : GI) (a : Ang) (d : GapI) (hd : d.valid) :
    ∃ b, diff g a b = d := by
  obtain ⟨i, hi, rfl | rfl⟩ := gap_cases d hd
  · exact ⟨_, (diff_exact _ _ _ hi).mpr rfl⟩
  · exact ⟨_, (diff_open _ _ _ hi).mpr ⟨1/2, by constructor <;> norm_num, rfl⟩⟩

end OAI.Geometry.PlaneColoring.Angular
