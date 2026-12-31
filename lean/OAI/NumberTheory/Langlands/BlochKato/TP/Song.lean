module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Hymn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Braid

/-!
# Strengthened Y to match the pro-lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d]
variable {D : Cadre K} {P : D.Pigment}

abbrev Song (B : Braid D P) (χ : Chime K d) (R : Rates K) :=
  Y.Hymn D P (B.sm 0) χ R

end OAI.NumberTheory.Langlands.BlochKato.TP
