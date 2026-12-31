module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.OpBasic

/-!
# Short twists detect regular-pair operators

A component of the kinematics argument for MUL.
Here “short” refers to compact time support on every seam; no shortness
requirement on unary twists.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Fabric

variable {R : Type} [Ring R]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
local notation "D" => HD I K

/-- Detect a zero-fee two-cut operator by all-short tests. -/
def TrustShort (F : Fabric R D) : Prop :=
  ∀ {a b : D}, 0 ≤ a → 0 ≤ b → F.Reg {a,b} →
    ∀ θ : F.Op F {a,b} 0, (∀ d, d.AllShort → θ.diag d = 0) → θ = 0

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
