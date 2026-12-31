module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last

/-!
# A receiver at a camera

This low dependency header specifies the output of Camera for Replay
and the shape of the receivers at the two slots. Price criteria for
the receivers (obtainable by display via probe) are given elsewhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


variable {G : Sweep.Grid} {X Y : RatSlot} {f : ℝ}
    {P : Partner Y f} {h : Colors Y} {E : Edge G X Y 0} {F : Film E P h}


/-- Output target of Camera. -/
def Recorded (F : Film E P h) (tags : ℕ → Tags E.S) (n : ℕ → ℕ) (carry : Carry X) : Prop :=
  ∃ O : Ore E, Resolves O f carry ∧ Cameras O F tags n

/-- Range of y-evaluation labels needed on invoices. -/
abbrev Pixel (G : Sweep.Grid) := {u : ℚ // -(G.h : ℚ) / 2 ≤ u}

/-- An array of receivers on a slot. -/
structure Receiver (Y : RatSlot) where
  C : TriCat.{0}
  q : Price C
  see : ℚ → Y.Act ⥤ C
