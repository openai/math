module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Dial
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime

/-!
# Span guarantee (small interface)
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type}

/-- Assumptions about the marker set, rates and observable. -/
structure Rated (r : Radar K J) (l : LieQuotient K) : Prop where
  valid : r.R.Valid
  taxed : Pixel.Taxed l r.S
  letter (i j) : Pixel.Letter l (fun z => r.X z i j)

/-- Needed to budget echo width while drawing a Track. -/
def SpanAPI : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    {J : Type} [Fintype J] {r : Radar K J} {l : LieQuotient K},
    Rated r l →
    ∀ {I : ℕ → Type} {D : Dial K I}, D.OK → RowQP (D.span r)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
