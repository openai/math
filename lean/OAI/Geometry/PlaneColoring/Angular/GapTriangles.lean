module

public import OAI.Geometry.PlaneColoring.Angular.GapCodes

/-!
# Triangles of gaps

If either of the two successive gaps is exact, their codes add.
For two open gaps there are three possible outcomes depending on
whether the sum of two numbers in (0,1) is below, equal or above 1.
All are attainable even when the first gap is given.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular
open Pipes Book SIMD
open Set

variable {i j : SlotId}

private theorem exact_ok (hi : i.valid) :
    (exactGap i).valid ∧ isOpenGap (exactGap i) = false := by
  revert i; decide

private theorem open_ok (hi : i.valid) :
    (openGap i).valid ∧ isOpenGap (openGap i) := by
  revert i; decide

private theorem both_open (hi : i.valid) (hj : j.valid) (f : GapI) :
    feasible (openGap i) (openGap j) f ↔
      shiftGap 2 (i.plus j) = f ∨ shiftGap 3 (i.plus j) = f ∨ shiftGap 1 (i.plus j) = f := by
  have calcEq :
      let s := addCode (openGap i) (openGap j)
      shiftGap 2 (i.plus j) = s ∧ shiftGap 3 (i.plus j) = s+1 ∧
      shiftGap 1 (i.plus j) = (if s == 0 then 11 else s-1) := by
    revert i j; decide
  rw [calcEq.1, calcEq.2.1, calcEq.2.2]
  simp [feasible, (open_ok hi).1, (open_ok hi).2, (open_ok hj).1, (open_ok hj).2]

private theorem sums (g : GI) (a : Ang) (P : GapI → Prop)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    P 2 ∨ P 3 ∨ P 1 ↔
    ∃ y ∈ Ioo (0:ℝ) 1, P (diff g a (go g a (x+y))) := by
  have one : (1 : SlotId).valid := rfl
  have low (z : ℝ) (hl : 0 < z) (hu : z < 1) :
      diff g a (go g a z) = 1 :=
    (diff_one ..).mpr ⟨_, ⟨hl,hu⟩, rfl⟩
  have mid : diff g a (go g a 1) = 2 :=
    (diff_exact _ _ _ one).mpr (go_one ..)
  have high (z : ℝ) (hl : 1 < z) (hu : z < 2) :
      diff g a (go g a z) = 3 := by
    refine (diff_open _ _ _ one).mpr ⟨z-1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← go_one, ← go_add, add_sub_cancel]
  obtain ⟨h₁, h₂⟩ := hx
  constructor
  · rintro (h|h|h)
    · exact ⟨1-x, ⟨by linarith, by linarith⟩, by rwa [add_sub_cancel, mid]⟩
    · exact ⟨1-x/2, ⟨by linarith, by linarith⟩, by rwa [high _ (by linarith) (by linarith)]⟩
    · exact ⟨(1-x)/2, ⟨by linarith, by linarith⟩, by rwa [low _ (by linarith) (by linarith)]⟩
  · rintro ⟨y, ⟨_, _⟩, h⟩
    rcases lt_trichotomy (x+y) 1 with h'|h'|h'
    · rw [low _ (by linarith) h'] at h
      exact .inr (.inr h)
    · rw [h', mid] at h
      exact .inl h
    · rw [high _ h' (by linarith)] at h
      exact .inr (.inl h)

private theorem feasible_open (g : GI) (a b : Ang)
    (hj : j.valid) (f : GapI) :
    feasible (diff g a b) (openGap j) f ↔
      ∃ y ∈ Ioo (0:ℝ) 1, diff g a (go g (shift g b j) y) = f := by
  obtain ⟨i, hi, h | h⟩ := gap_cases _ (diff_valid g a b)
  · rw [h]
    have addEq : addCode (exactGap i) (openGap j) = openGap (i.plus j) := by
      clear h; revert i j; decide
    simp only [feasible, (exact_ok hi).1, (exact_ok hi).2, (open_ok hj).1, addEq,
               Bool.false_and, Bool.or_false, Bool.true_and, beq_iff_eq]
    rw [(diff_exact _ _ _ hi).mp h, shift_shift _ _ hi hj]
    have E (y) (hy : y ∈ Ioo (0:ℝ) 1) :
        diff g a (go g (shift g a (i.plus j)) y) = openGap (i.plus j) :=
      (diff_open _ _ _ (SlotId.plus_valid hi hj)).mpr ⟨_, hy, rfl⟩
    constructor
    · obtain ⟨y, hy⟩ := nonempty_Ioo.mpr (zero_lt_one (α := ℝ))
      exact fun e => ⟨y, hy, (E y hy).trans e⟩
    · rintro ⟨y, hy, e⟩
      exact (E y hy).symm.trans e
  · rw [h, both_open hi hj]
    obtain ⟨x, hx, rfl⟩ := (diff_open _ _ _ hi).mp h
    simp only [go_shift, shift_shift _ _ hi hj, ← go_add, diff_shift _ _ _ (SlotId.plus_valid hi hj)]
    exact sums g a (fun d => shiftGap d (i.plus j) = f) x hx

theorem feasible_iff (g : GI) (a b : Ang) (e f : GapI) :
    feasible (diff g a b) e f ↔ ∃ c, diff g b c = e ∧ diff g a c = f := by
  by_cases he : e.valid
  · obtain ⟨j, hj, rfl|rfl⟩ := gap_cases e he
    · simp [feasible, he, (exact_ok hj).2, diff_valid, diff_exact _ _ _ hj, diff_shift _ _ _ hj,
            shiftGap]
    · rw [feasible_open _ _ _ hj]
      constructor
      · rintro ⟨y, hy, h⟩
        exact ⟨_, (diff_open _ _ _ hj).mpr ⟨_, hy, rfl⟩, h⟩
      · rintro ⟨_, h, h'⟩
        obtain ⟨y, hy, rfl⟩ := (diff_open _ _ _ hj).mp h
        exact ⟨_, hy, h'⟩
  · constructor
    · simp [feasible, he]
    · rintro ⟨_, rfl, _⟩
      exact (he (diff_valid ..)).elim

theorem diff_feasible (g : GI) (a b c : Ang) :
    feasible (diff g a b) (diff g b c) (diff g a c) :=
  (feasible_iff ..).mpr ⟨_, rfl, rfl⟩

end OAI.Geometry.PlaneColoring.Angular
