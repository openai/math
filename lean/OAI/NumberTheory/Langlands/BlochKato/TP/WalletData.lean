module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Wallet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.LoanData

/-!
# Canonical currency
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Scale CX

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : ℕ → Type} {R : Rates K} {A : Aura K}

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem CX.Pocket.tableau {d : HD I K} (hd : Pocket A.panel d) :
    A.Tableau d (reps d) :=
  ⟨hd.rect, ⟨fun i => by rw [hd.rect]; exact (A.hbar I).null.zero_mem, hd.high⟩, draw d⟩

def Studio.Aura.Shines.wallet (h : A.Shines R) (q : QBatch I) : Wallet (A.dust I).X where
  cheap d f := ∀ hd : Pocket A.panel d,
    Loan (h.table q hd.tableau) (h.table q hd.tableau) f 1
  red d f := ∀ hd : Pocket A.panel d,
    SignalRed (h.table q hd.tableau) f
  tiny d f := ∀ hd : Pocket A.panel d,
    Loan (h.table q hd.tableau) (h.table q hd.tableau) f (-(N.log ^ 6)).exp
  blink d e f := ∀ (hd : Pocket A.panel d) (he : Pocket A.panel e),
    Loan (h.table q hd.tableau) (h.table q he.tableau) f (N.log ^ 4).exp

end OAI.NumberTheory.Langlands.BlochKato.TP
