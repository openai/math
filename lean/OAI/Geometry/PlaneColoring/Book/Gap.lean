module

public import OAI.Geometry.PlaneColoring.Pipes.HarpGap
public import OAI.Geometry.PlaneColoring.Book.View

/-! Angular gap codes, including as read in a view. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Book
open Pipes Sound

def gapI (d : Gap) : GapI := BitVec.ofNat 4 d.val

def GapI.decode (d : GapI) : Gap := d.toNat

@[simp]
lemma valid_gapI (d : Gap) : (gapI d).valid := by
  revert d; decide

@[simp]
lemma decode_gapI (d : Gap) : (gapI d).decode = d := by
  revert d; decide

lemma gapI_injective : Function.Injective gapI :=
  Function.LeftInverse.injective decode_gapI

lemma gapI_decode (d : GapI) : d.valid → gapI d.decode = d := by
  revert d; decide

lemma gapI_neg (d : Gap) : gapI (-d) = (gapI d).flip := by
  revert d; decide

lemma gapI_add_six (d : Gap) : gapI (d+6) = (gapI d).opp := by
  revert d; decide

lemma gapI_sgn (g : GI) (d : Gap) : gapI (g.frame.sgn d) = g.gap (gapI d) := by
  unfold Frame.sgn GI.gap
  rw [GI.rev_frame]
  cases g.rev
  · rfl
  · exact gapI_neg _

variable {H : Cover} {s : Score H}

namespace View

/-- Gap code read in this view; arguments are physical angles. -/
def gap (v : View s) (a b : Ang) : GapI :=
  gapI (v.f.frame.sgn (Pipes.gap a b))

/-- Pair read in this view; arguments are physical angles. -/
def pair (v : View s) (a b : Ang) : Pair :=
  ⟨v.pipe a, v.gap a b, v.pipe b⟩

@[simp]
lemma valid_gap (v : View s) (a b : Ang) : (v.gap a b).valid :=
  valid_gapI _

lemma gap_local (v : View s) (a b : Ang) :
    v.gap (v.f.frame.sgn a) (v.f.frame.sgn b) = gapI (Pipes.gap a b) := by
  rw [gap, gap_sgn, Frame.sgn_sgn]

lemma pair_local (v : View s) (a b : Ang) :
    v.pair (v.f.frame.sgn a) (v.f.frame.sgn b) =
      ⟨v.read a, gapI (Pipes.gap a b), v.read b⟩ := by
  rw [pair, gap_local]; rfl

lemma gap_swap (v : View s) (a b : Ang) :
    v.gap a b = (v.gap b a).flip := by
  rw [gap, Pipes.gap_swap, Frame.sgn_neg, gapI_neg]; rfl

lemma pair_swap (v : View s) (a b : Ang) :
    v.pair a b = (v.pair b a).swap := by
  rw [pair, gap_swap]; rfl

lemma gap_self (v : View s) (a : Ang) : v.gap a a = 0 := by
  rw [gap, Pipes.gap_self, Frame.sgn_zero]
  rfl

lemma gap_eq_zero (v : View s) (a b : Ang) :
    v.gap a b = 0 ↔ b = a := by
  rw [gap, ← show gapI 0 = 0 from rfl, gapI_injective.eq_iff]
  cases h : v.f.frame.rev <;> simp only [Frame.sgn, h] <;> simp [Pipes.gap_eq_zero]

lemma gap_eq_six (v : View s) (a b : Ang) :
    v.gap a b = 6 ↔ b = a + 3 := by
  rw [gap, ← show gapI 6 = 6 from rfl, gapI_injective.eq_iff]
  unfold Frame.sgn
  split
  · rw [neg_eq_iff_eq_neg, show -(6 : Gap) = 6 by decide, Pipes.gap_eq_six]
  · exact Pipes.gap_eq_six

lemma gap_of_rev_eq (v w : View s) (h : v.f.rev = w.f.rev) (a b : Ang) :
    v.gap a b = w.gap a b := by
  unfold gap Frame.sgn
  change v.f.frame.rev = w.f.frame.rev at h
  rw [h]

variable [Sound]

lemma gap_delta (v w : View s) (a b : Ang) :
    (v.delta w).gap (v.gap a b) = w.gap a b := by
  rw [gap, ← gapI_sgn, frame_delta, Frame.sgn_mul, Frame.sgn_inv, Frame.sgn_sgn]; rfl

lemma gap_turn (v : View s) (g : GI) (hg) (a b : Ang) :
    (v.turn g hg).gap a b = g.gap (v.gap a b) := by
  simpa using (v.gap_delta (v.turn g hg) a b).symm

variable [Census s]

lemma pair_delta (v w : View s) (h : v.x = w.x) (a b : Ang) :
    (v.pair a b).turn (v.delta w) = w.pair a b := by
  simp [Pair.turn, pair, gap_delta, v.pipe_delta _ h]

lemma pair_turn (v : View s) (g : GI) (hg) (a b : Ang) :
    (v.turn g hg).pair a b = (v.pair a b).turn g := by
  simpa using (v.pair_delta (v.turn g hg) rfl a b).symm

end View

def PairActual (s : Score H) (p : Pair) : Prop :=
  ∃ (v : View s) (a b : Ang), v.pair a b = p

def PairCoverage (s : Score H) (P : Pair → Prop) : Prop :=
  ∀ (v : View s) (a b : Ang), P (v.pair a b)

end OAI.Geometry.PlaneColoring.Book
