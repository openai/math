module

public import OAI.Geometry.PlaneColoring.Angular.WitnessConditions

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular

open OAI.Tactic
open Pipes Book SIMD

/-! Base change for parallel arcs

Given an anchor and a beat relative to that anchor at gap d, normalize
by rotating slots back `sextant d` steps, so the resulting gap code is
0 or 1 and we have a parallel arc. The beat's original slot becomes
slot `sextant d` in that arc. Throughout, slot arguments are in ambient
orientation (but tune fields are in view orientation).
 -/

section

variable {H : Cover} {s : Score H}
variable {K A M : Type}

def normGap (d : GapI) : GapI :=
  if isOpenGap d then 1 else 0

def back (d : GapI) : SlotId :=
  (sextant d).flip

theorem sextant_valid {d : GapI} (hd : d.valid) : (sextant d).valid := by
  revert d; decide

theorem shiftGap_back {d : GapI} (hd : d.valid) :
    shiftGap d (back d) = normGap d := by
  revert d; decide

def quietTune (t : Tune) : Bool :=
  quiet t.a0 && quiet t.a1 && quiet t.a2 && quiet t.a3 && quiet t.a4 && quiet t.a5

theorem quietTune_of (t : Tune) (h : ∀ j : SlotId, j.valid → quiet (t.get j)) :
    quietTune t := by
  simp only [quietTune, Bool.and_eq_true, and_assoc]
  exact ⟨h 0 rfl, h 1 rfl, h 2 rfl, h 3 rfl, h 4 rfl, h 5 rfl⟩

namespace Params
variable (p : Params K A M) (k : K) (i : EndId)

def slot (t : Tune) (j : SlotId) : Q :=
  t.get (j.reflect (p.rev k i))

def shiftTune (t : Tune) (j : SlotId) : Tune :=
  t.rot (j.reflect (p.rev k i))

def normZone (z : Zone) (d : GapI) : Zone :=
  p.shiftZone k z (back d)

def normArc (t : Tune) (z : Zone) (d : GapI) : PArc :=
  ⟨p.shiftTune k i t (back d), p.normZone k z d, normGap d⟩

theorem slot_shift_flip (t : Tune) {j : SlotId} (hj : j.valid) :
    p.slot k i (p.shiftTune k i t j.flip) j = t.get 0 := by
  rw [slot, shiftTune, Six.get_rot _ _ (SlotId.reflect_valid _ hj)]
  congr 1
  generalize p.rev k i = r
  revert j r; decide

end Params

namespace Setup
variable (w : Setup s K A M) {i : EndId}

theorem slot_tune (c : w.Config) (hi : w.used (w.key c) i) (b : Ang)
    {j : SlotId} (hj : j.valid) :
    w.slot (w.key c) i (tune (w.view c i) b) j =
      w.pipe (w.key c) i (w.read c (shift (w.ambient c) b j)) := by
  rw [Params.slot, tune_get _ _ (SlotId.reflect_valid _ hj),
      w.shift_view _ hi _ hj, w.pipe_ok c i _ hi]

theorem normalize (c : w.Config) (hi : w.used (w.key c) i) (a b : Ang)
    {col : Column A} (ha : w.Anchor col c a) :
    w.Parallel (w.key c) col i
      (w.normArc (w.key c) i (tune (w.view c i) b)
        (w.zone (w.key c) (w.read c b)) (diff (w.ambient c) a b)) := by
  have hd := diff_valid (w.ambient c) a b
  have hj : (back (diff (w.ambient c) a b)).valid :=
    SlotId.flip_valid (sextant_valid hd)
  refine ⟨hi, ?_, c, a, shift (w.ambient c) b (back (diff (w.ambient c) a b)), rfl, ha, ?_⟩
  · simp only [Params.normArc, normGap]
    split <;> simp
  rw [Params.normArc, Params.normZone, Params.shiftTune, parc,
      w.rot_tune c hi _ hj, w.zone_shift _ _ hj, diff_shift _ _ _ hj, shiftGap_back hd]

end Setup

end

/-! Single notes

A common projection of both kinds of arcs: an individual pipe from some
symbol, keeping track of zone and gap from anchor. Every note can lift
back to a serial and to a parallel arc. A soft note (quiet pipe in open
cells) even lifts to arcs quiet all around.
 -/

section

variable {H : Cover} {s : Score H}
variable {K A M : Type}

def Params.softNote (p : Params K A M) (k : K) (q : Q) (z : Zone) (d : GapI) : Bool :=
  quiet q && p.isOpenZone k z && isOpenGap d

namespace Setup
variable (w : Setup s K A M)

def Note (k : K) (col : Column A) (i : EndId) (q : Q) (z : Zone) (d : GapI) : Prop :=
  w.used k i ∧
  ∃ c a b, w.key c = k ∧ w.Anchor col c a ∧
    w.pipe k i (w.read c b) = q ∧ w.zone k (w.read c b) = z ∧ diff (w.ambient c) a b = d

variable [Sound] [Census s] [SweepHypotheses s]
variable {k : K} {col : Column A} {i : EndId} {q : Q} {z : Zone} {d : GapI}

variable {w} in
theorem Note.smooth (h : w.Note k col i q z d) :
    ∃ c a b, w.key c = k ∧ w.Anchor col c a ∧
      w.pipe k i (w.read c b) = q ∧ w.zone k (w.read c b) = z ∧ diff (w.ambient c) a b = d ∧
      (w.softNote k q z d →
        w.soft k (w.read c b) ∧
        ∀ j : SlotId, j.valid → quiet ((tune (w.view c i) b).get j)) := by
  by_cases hs : w.softNote k q z d
  · obtain ⟨hi, c, a, b, rfl, ha, hq, rfl, rfl⟩ := h
    obtain ⟨y, hy⟩ : ∃ y, w.SoftStep c a b (w.rev (w.key c) i) y := by
      obtain ⟨_, hy⟩ := (w.soften c a b (w.rev (w.key c) i)).exists
      exact ⟨_,hy⟩
    simp only [Params.softNote, quiet, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
    obtain ⟨⟨⟨hoff, heq⟩, hz⟩, hd⟩ := hs
    refine ⟨c, a, y, rfl, ha, ?_, hy.zone.trans (w.open_cells_read _ _ _ hz),
            hy.gap.trans (open_cell _ _ hd), fun _ => ⟨hy.soft, fun j hj =>
              ((pad_iff ..).mp (hy.slot i hi j hj)).1⟩⟩
    rw [hy.hush_pipe i hi, Params.skey, sarc, Params.stones]
    simp only [Four.get_of, hi, ↓reduceIte, Bool.xor_self, hq]
    rw [w.pipe_ok c i _ hi] at hq
    rw [w.ty_ok c i hi, ← View.pipe_ty _ b, hq]
    exact hush_tone q (hq ▸ View.pipe_valid ..) (by simpa using hoff) heq
  · obtain ⟨_, c, a, b, hk, ha, hq, hz, hd⟩ := h
    exact ⟨c, a, b, hk, ha, hq, hz, hd, fun h => (hs h).elim⟩

end Setup

end

end OAI.Geometry.PlaneColoring.Angular
