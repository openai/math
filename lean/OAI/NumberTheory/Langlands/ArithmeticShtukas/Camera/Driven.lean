module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Receiver
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.Probe.Slot

/-!
# Probe criterion for a receiver
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac


open DG Probe

variable {Y : RatSlot}

def Driven (G : Sweep.Grid) (R : Receiver Y) : Prop :=
  ∃ (A : DGCat.{0}) (_ : Stable A) (P : Price A.triCat)
    (d : ℕ) (F : Y.Act ⥤ (cat ℚ (one d) A).triCat)
    (j : A.triCat ⥤ R.C) (V : (Unit → ℂ) → Price (cat ℚ (one d) A).triCat),
    d ≤ G.d ∧ P.Complete ∧ Model (one d) (tests ℚ (one d) A) P V ∧
    (Y.P I).Display (V (here I)) F ∧ P.Display R.q j ∧
    ∀ u, Nonempty (((F ⋙ tests ℚ (one d) A (pt u)) ⋙ j) ≅ R.see u)
