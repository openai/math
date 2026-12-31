module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Presents
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Advent

/-!
# Vestment: Solo production
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def Vestment (R : Rates K) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {Δ ι d : Type}
    [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι]
    [Fintype d] [DecidableEq d] [Nonempty Δ] [Nonempty ι],
    ∀ c : Cargo K p Δ ι d, Advent c → Crown.Header R c

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
