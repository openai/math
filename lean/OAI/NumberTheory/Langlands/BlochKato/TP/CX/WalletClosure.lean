module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.WalletAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.WalletCore
import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.FetchClosure

/-!
# Currency validation closure
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]


theorem wallet : WalletAPI K := by
  exact ⟨fun h q => wallet_valid h q (fun ds du => Regen.fetchAPI K h q ds du)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
