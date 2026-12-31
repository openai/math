module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dais
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Scalar

/-!
# Finite Y output predicate, in Cadre language

The three estimates for a finite Y operator on scalar Pulse. Uniform
constants. This is the payload of Y, alongside separate Radius data.
For actual instantiation see other files.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d]

def Fuse (D : Cadre K) (P : D.Pigment) (χ : Chime K d) (R : Rates K) : Prop :=
  ∃ sm, D.Oiled sm ∧ ∃ k : Knobs,
    ∀ z, D.b z = 1 → ∀ m [NeZero m], 2 ≤ m →
      ∃ Z, (dais χ R D.b z m (D.X (Coef.pair m)) (sm m) (P.low m)).Laws k Z

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
