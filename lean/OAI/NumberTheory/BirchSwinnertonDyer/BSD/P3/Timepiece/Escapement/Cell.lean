module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Clip

/-!
# Unit cells, gates, interval projectors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

def Ramp.Seg.covers (s : Ramp.Seg) (j : ℤ) : Prop :=
  s.lo ≤ j ∧ j + 1 ≤ s.hi

def Ramp.Seg.misses (s : Ramp.Seg) (j : ℤ) : Prop :=
  j + 1 ≤ s.lo ∨ s.hi ≤ j

open Ramp

namespace Cast

open Category Preadditive Filter Classical

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {s t : Seg} {a b : ℝ}
variable {i j : ℤ}

def cell (j : ℤ) : Seg := ⟨j, j + 1, by simp⟩

def unitCell : Seg := ⟨0, 1, zero_le_one⟩

theorem cell_width (j : ℤ) : (cell j).w = 1 := by simp [cell, Seg.w]

theorem floor_iff : ⌊a⌋ = j ↔ Has (cell j) a := Int.floor_eq_iff

theorem match_cell (h : Has (cell i) a) (h' : Has (cell j) a) : i = j :=
  (floor_iff.mpr h).symm.trans (floor_iff.mpr h')

theorem not_miss (hs : Has s a) (hj : Has (cell j) a) : ¬ s.misses j := by
  rintro (h|h)
  · exact hj.2.not_ge (h.trans hs.1)
  · exact hs.2.not_ge (h.trans hj.1)

def passive : Act := lift unitCell

/-- The chosen gate identification. -/
def gate (j : ℤ) : mark C passive ≅ mark C (win (cell j)) :=
  ferry ((show unitCell.w = 1 by simp [unitCell, Seg.w]).trans (cell_width j).symm) ≪≫
    openWin _

def across {X Y : C} (e : X ≅ Y) : End Y →+* End X where
  toFun f := e.hom ≫ f ≫ e.inv
  map_one' := by simp [End.one_def]
  map_mul' _ _ := by simp [End.mul_def]
  map_zero' := by erw [zero_comp, comp_zero]
  map_add' _ _ := by erw [add_comp, comp_add]

def read (s : Seg) (j : ℤ) : Hop C (win s) passive :=
  clip s (cell j) ≫ (gate j).inv

def send (s : Seg) (j : ℤ) : Hop C passive (win s) :=
  (gate j).hom ≫ clip (cell j) s

def band (j : ℤ) (a b : ℝ) : End (mark C passive) :=
  across (gate j) (streak (cell j) a b)

def above (j : ℤ) (a : ℝ) : End (mark C passive) :=
  band j a (cell j).hi

theorem band_eq :
    band (C := C) j a b = (gate j).hom ≫ streak (cell j) a b ≫ (gate j).inv :=
  by rfl

theorem streak_read :
    streak (C := C) s a b ≫ read s j = read s j ≫ band j a b := by
  rw [read, band_eq, assoc, Iso.inv_hom_id_assoc, ← assoc, ← clip_streak, assoc]

theorem send_streak :
    send (C := C) s j ≫ streak s a b = band j a b ≫ send s j := by
  rw [send, band_eq, assoc, clip_streak, assoc, assoc, Iso.inv_hom_id_assoc]

theorem read_send :
    read (C := C) s j ≫ send s j = streak s (cell j).lo (cell j).hi := by
  rw [read, send, assoc, Iso.inv_hom_id_assoc, clip_round]

theorem read_zero (h : s.misses j) : read (C := C) s j = 0 := by
  have : clip (C := C) s (cell j) = 0 :=
    clip_guard.eq zero_guard (fun _ hs hj ↦ (not_miss hs hj h).elim)
  rw [read, this, zero_comp]

theorem send_zero (h : s.misses j) : send (C := C) s j = 0 := by
  have : clip (C := C) (cell j) s = 0 :=
    clip_guard.eq zero_guard (fun _ hj hs ↦ (not_miss hs hj h).elim)
  rw [send, this, comp_zero]

theorem step_read (h : t ≤ s) (hc : t.covers j) :
    step (win_anti h) ≫ read (C := C) t j = read s j := by
  rw [read, read, ← assoc]
  congr 1
  exact ((step_guard h).comp clip_guard).eq clip_guard
    (fun _ _ hj ↦ by simp [Within.has (show Within (cell j) t from hc) hj])

theorem send_step (h : t ≤ s) (hc : s.covers j) :
    send (C := C) s j ≫ step (win_anti h) = send t j := by
  rw [send, send, assoc]
  congr 1
  exact (clip_guard.comp (step_guard h)).eq clip_guard
    (fun _ hj _ ↦ by simp [Within.has (show Within (cell j) s from hc) hj])

theorem send_step_read (h : t ≤ s) :
    send (C := C) s i ≫ step (win_anti h) ≫ read t j =
      if i = j then band i s.lo s.hi ≫ band j t.lo t.hi else 0 := by
  rw [send, read, assoc, ← assoc (step _), ← assoc (clip (cell i) s)]
  have p := clip_guard (C := C) (s := cell i) |>.comp
    ((step_guard h).comp (clip_guard (t := cell j)))
  by_cases e : i = j
  · subst j
    have hq := p.eq (streak_guard (a := s.lo) (b := s.hi) |>.comp
      (streak_guard (a := t.lo) (b := t.hi))) (by intro x hi _; simp [hi]; rfl)
    rw [_root_.ite_eq_left rfl, band_eq, band_eq, hq, assoc, assoc, assoc, Iso.inv_hom_id_assoc]
  · have hq := p.eq zero_guard (fun _ hi hj ↦ (e (match_cell hi hj)).elim)
    rw [_root_.ite_eq_right e, hq, zero_comp, comp_zero]

theorem band_of_covers (h : s.covers j) : band (C := C) j s.lo s.hi = 𝟙 _ := by
  have w : Within (cell j) s := h
  rw [band_eq, ← clip_round, w.clip_back, id_comp, Iso.hom_inv_id]

theorem send_read_of_covers (h : s.covers i) :
    send (C := C) s i ≫ read s j = if i = j then 𝟙 _ else 0 := by
  have q := send_step_read (C := C) (i := i) (j := j) (le_refl s)
  rw [step_refl, id_comp] at q
  rw [q]
  split
  · subst j; rw [band_of_covers h, id_comp]
  rfl

theorem band_sub :
    band (C := C) j a b = above j a - above j (max a b) := by
  rw [above, above, band, band, band, ← map_sub]
  exact congrArg _ streak_sub

theorem above_mul :
    above (C := C) j a * above j b = above j (max a b) := by
  rw [above, above, above, band, band, band, ← map_mul, End.mul_def]
  congr 1
  exact (streak_hi_guard.comp streak_hi_guard).eq streak_hi_guard
    (by intro x h _; simp [h, and_comm])

theorem above_start : above (C := C) j j = 1 :=
  band_of_covers (s := cell j) ⟨le_rfl, le_rfl⟩

theorem above_stop : above (C := C) j (j + 1) = 0 := by
  rw [above]
  change band _ (cell j).hi (cell j).hi = _
  rw [band_sub, max_self, sub_self]

theorem band_binary (hs : Within s (cell j)) (ht : Within t (cell j)) (h : s.w = t.w) :
    ∃ f g : End (mark C passive), f * g = band j s.lo s.hi ∧ g * f = band j t.lo t.hi := by
  let e := (openWin (C := C) s).symm ≪≫ ferry h ≪≫ openWin t
  refine ⟨across (gate j) (clip (cell j) t ≫ e.inv ≫ clip s (cell j)),
    across (gate j) (clip (cell j) s ≫ e.hom ≫ clip t (cell j)), ?_, ?_⟩
  · rw [band, ← map_mul, End.mul_def, assoc, assoc, ← assoc (clip t _), ht.clip_back,
      id_comp, Iso.hom_inv_id_assoc, clip_round]
  · rw [band, ← map_mul, End.mul_def, assoc, assoc, ← assoc (clip s _), hs.clip_back,
      id_comp, Iso.inv_hom_id_assoc, clip_round]

theorem sum_read_send (S : Finset ℤ) (h : ∀ j, ¬ s.misses j → j ∈ S) :
    ∑ j ∈ S, read (C := C) s j ≫ send s j = 𝟙 _ := by
  simp_rw [read_send]
  have p (j : ℤ) : Guard (streak (C := C) s (cell j).lo (cell j).hi) (Has (cell j)) :=
    streak_guard
  apply sample_ext
  filter_upwards [eventually_all_finset S |>.mpr (fun j _ ↦ p j)] with u pu hu
  rw [comp_id, comp_sum]
  have m := h ⌊u.lo⌋ (not_miss hu (floor_iff.mp rfl))
  rw [Finset.sum_eq_single_of_mem _ m, pu _ m hu, _root_.ite_eq_left (floor_iff.mp rfl)]
  intro j hj ne
  rw [pu _ hj hu, _root_.ite_eq_right (fun v ↦ ne (floor_iff.mpr v).symm)]

end Cast

namespace Ramp.Seg

def spots (s : Seg) : Finset ℤ := Finset.Ico ⌊s.lo⌋ ⌈s.hi⌉

theorem mem_spots {s : Seg} {j : ℤ} : j ∈ s.spots ↔ ¬ s.misses j := by
  rw [spots, Finset.mem_Ico, Int.lt_ceil, misses, not_or, not_le, not_le, Int.floor_le_iff]

end Ramp.Seg

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
