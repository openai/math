module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.MapPad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PadAPI

/-! # Restriction of spaces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q] [Module ℝ P] [Module ℝ Q]
  [Lattice P] [Lattice Q] {g : P →ₗ[ℝ] Q}
variable {A : Chart P} {A' : Chart Q}

abbrev Space.restrictPole (X : Space (Cost Q)) (hg : A.Respects g A') :
    Space (Cost P) where
  R := X.R
  E := X.E
  B := Pad.restrictPole X.B hg

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
