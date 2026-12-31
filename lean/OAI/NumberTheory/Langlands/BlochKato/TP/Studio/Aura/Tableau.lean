module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar

/-!
# Rectangular stages after zoom
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Aura

variable (A : Aura K) (I : ℕ → Type)

abbrev hbed := A.P.hbed I A.b

abbrev hbar := A.P.hbar I A.b

variable {I}

/-- A rectangular, high twist with chosen representatives. -/
structure Tableau (d : HD I K) (f : ∀ n, I n → Paint K) : Prop where
  rect : d.2 = 0
  high : (A.hbar I).High d
  draw : Draw d f

/-- Finite precursor on the input Cadre: ambient pulses. -/
abbrev face (n : ℕ) := A.D.M (dark n)

/-- Finite precursor on the input Cadre: tuples in a rectangle. -/
abbrev etch (f : ∀ n, I n → Paint K) (n : ℕ) :=
  ∀ i, A.D.X (dark n) (f n i).1

/-- Pigment on the finite tuple. -/
def etching (f : ∀ n, I n → Paint K) (n : ℕ) (r : ℝ) : Set (A.etch f n) :=
  {x | ∀ i, (x i).val ∈ A.dye.low (mg n) (f n i).1 r}

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
