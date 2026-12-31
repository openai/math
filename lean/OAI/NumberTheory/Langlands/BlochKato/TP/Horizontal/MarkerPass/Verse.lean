module

public import OAI.NumberTheory.Langlands.ED.Width
public import OAI.NumberTheory.Langlands.BlochKato.TP.Chime

/-!
# Marker pass
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open ED

variable {K d J : Type} [Group K] [Fintype d] [Fintype J]

/-- The marker heights needed for charging a row movement.
One marker per row. -/
structure MarkerPass (χ : Chime K d) (X : TimeGroup K → Matrix J J ℝ)
    (pm : J → d → GaussRat) : Prop where
  wt (i) : χ.wt (GaussRat.toComplex ∘ pm i) = 1
  pair (i) (a : ℕ) (s : ℤ) (c : J → ℤ) (z : TimeGroup K) :
    χ.pair (GaussRat.toComplex ∘ (a • s • pm i))
      (GaussRat.toComplex ∘ (-(a • ∑ j, c j • pm j))) z =
      ∑ j, ((a : ℝ) * (s * X z i j - c j)) ^ 2

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
