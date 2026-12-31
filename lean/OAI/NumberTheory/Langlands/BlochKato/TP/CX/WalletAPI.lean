module

public import OAI.NumberTheory.Langlands.BlochKato.TP.WalletData

/-!
# Currency validation
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]


variable (K) in
class WalletAPI : Prop where
  valid {I : ℕ → Type} {R : Rates K} {A : Aura K} (h : A.Shines R) (q : QBatch I) :
    (h.wallet q).Valid A.panel

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
