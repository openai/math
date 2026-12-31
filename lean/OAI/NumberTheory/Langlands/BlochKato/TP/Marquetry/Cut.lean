module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Work
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Canvas
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Festival

/-! Marquetry supplement to FIN.Festival. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

abbrev yard (F : Festival A p I) (b : Board) : Yard A p I :=
  ⟨⟨F.J,F.S,b⟩,F.tier⟩

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable (K) in
def API : Prop :=
  ∀ {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (T : Tablet K A.E.R) (_ : Canvas A p T) (F : Festival A p I) (_ : F.Hyp),
  ∀ᶠ b in boards, ∃ V, Seasoned T F.J F.ρ V ∧
    ∀ w ∈ F.S, w ≠ arch → (yard F b).Work T w V


end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
