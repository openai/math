module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flies
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- At each axis, label and dyadic stage, and each positive amplitude,
a pulse operator, with values on the page. -/
structure Flag (D : Cadre K) (S : Finset (Place ℚ)) (d : Type) where
  pole (x : ℕ) (p : d) (k a : ℕ) :
    (D.piano 0).Full →ₗ[D.E.R] (D.tower ((D.baseline S).page x k)).Full

/-- Quantitative growth and discrepancy estimates. -/
def Flag.Flown {D : Cadre K} {S : Finset (Place ℚ)} {d : Type} (f : Flag D S d)
    {dye : D.Pigment} (B : Braid D dye) : Prop :=
  ∀ x p, Flies (B.alto 0) (fun k => B.bass ((D.baseline S).page x k)) (f.pole x p)

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
