module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart

/-!
# A spare unit-width axis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (A : Chart P) (w : Widths)

/-- Spare axis of width one, with two noninterfering pole increments. -/
structure Spare (d : Cost P) (z : ℕ) (l l' : P) : Prop where
  wide : A.wide w (.inl z) d = 1
  width : A.width l = 1
  width' : A.width l' = 1
  nonneg : 0 ≤ l
  nonneg' : 0 ≤ l'
  sep : l ⊓ l' = 0

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
