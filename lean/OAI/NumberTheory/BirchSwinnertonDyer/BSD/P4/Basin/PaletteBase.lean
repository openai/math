module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Anchorage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Contact


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open _root_.CategoryTheory CategoryTheory Limits Shore Rec

variable (B : Basin)

/-- Recurrence setting for the paint comparison. -/
structure Bout (Y : Primary) (s : Soundings) (S : Finset Nat.Primes) : Prop where
  brisk : s.Brisk (B.pair Y)
  guard : Guarded S
  entry : Entry S Y
  high (p : Nat.Primes) (i : ℤ) : 1 ≤ s.β p i

variable {Y : Primary} (s : Soundings) (S : Finset Nat.Primes) (m : Marking Y)

/-- Contact at the singleton. -/
abbrev Touch := m.Contact (P3.Raw.Sheet.base B.toContext) (B.rock_valid B.bow)

/-- Matches at all indicated depths. -/
def Flush {m : Marking Y} (t : B.Touch m) : Prop :=
  ∀ p ∈ S, t.Matches p (s.β p 1)

lemma exists_flush : ∃ t : B.Touch m, B.Flush s S t :=
  m.exists_contact _ _ rfl _ _

variable {m} (t : B.Touch m)

/-- The Betti reading entering the new lane. -/
def dab : B.taper ⟶ (banks (B.lane Y)).lane 1 :=
  t.b ≫ (fog B.R).map (B.draw Y).carry.betti

/-- The raw column. -/
def fleck : B.taper ⟶ (banks (B.lane Y)).term 1 :=
  B.dab t ≫ ((banks (B.lane Y)).sum 1).inr

lemma potent_dab : (B.dab t).Potent :=
  t.b_potent.comp (whole_fog _).potent

lemma potent_fleck : (B.fleck t).Potent :=
  (B.potent_dab t).comp ((B.song Y).motif.weather.banks.easy.sum.inr.potent 1)

variable {B s S}

namespace Bout

variable (h : B.Bout Y s S)

include h in
lemma stable : Stable (B.pair Y).blocks (s.pin S) := B.pin_stable h.brisk h.guard h.entry

/-- The vertical complex. -/
abbrev vert := (B.song Y).motif.vert h.stable

def dye (t : B.Touch m) : B.taper ⟶ h.vert.slot.term 1 :=
  B.fleck t ≫ h.vert.qB 1

variable (m)

/-- Marked column in recurrence; see `Bout.paint_eq`. -/
def paint : B.taper ⟶ h.vert.slot.term 1 :=
  h.dye (B.exists_flush s S m).choose

lemma potent_dye {m : Marking Y} (t : B.Touch m) :
    (h.dye t).Potent :=
  (B.potent_fleck t).comp (((B.song Y).motif.outlay h.stable).qB.potent 1)

lemma potent_paint : (h.paint m).Potent :=
  h.potent_dye _

/-- Independence and closure. -/
structure Canonical : Prop where
  closed : h.paint m ≫ h.vert.d 1 = 0
  eq (t : B.Touch m) (hf : B.Flush s S t) : h.paint m = h.dye t

end Bout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
