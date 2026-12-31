module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last

/-!
# Final color scene and tags

Syntax for using a duet on stage for the sweep edge.
For the last step output compose through the left leg.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bill

open CategoryTheory UpperHalfPlane ArithmeticGeometry.Langlands.Slot LatticeModifications Sweep Replay

variable {M : Type} {G : Grid} {X Y : Cast}

@[instance_reducible]
def Cast.colors (Y : Cast) : Colors Y.C := ⟨Index,Y.shift⟩

variable (d : Duplex M X Y (G.label 0))

@[instance_reducible]
def Duplex.last : Edge G X.H Y.C 0 where
  S := d.stage.S ⋙ Y.left
  L := d.stage.L ⋙ Y.left
  β := Functor.whiskerRight d.stage.β _

def Duplex.lastTap (m : M) : d.last.S ⟶ d.last.S :=
  Functor.whiskerRight (d.stage.tap m) _

def labels {D E : TriCat.{0}} {S : D ⥤ E} (tap : M → (S ⟶ S)) (s : Finset M) : Tags S where
  Tag := s
  tap m := tap m

/-- Final camera receipt for given sequence of tag schedules, along trials. -/
def Duplex.Movie {f : ℝ} (P : Partner Y.C f) (s : ℕ → Finset M) (n : ℕ → ℕ) : Prop :=
  ∃ (O : Ore d.last) (F : Film d.last P Y.colors), F.Local ∧
    Resolves O f X.portable ∧ Cameras O F (fun i => labels d.lastTap (s i)) n

