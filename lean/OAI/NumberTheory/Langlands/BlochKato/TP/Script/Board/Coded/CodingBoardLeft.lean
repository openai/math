module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.Coded.CodingBoard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLeft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Twist
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingTwist

/-!
# Spectator twisting of coded boards
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {α P V : Type}
variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
variable [AddCommGroup P] [Lattice P]

theorem Board.Coded.left {b : Board (U.ranked C).cat α P V} {a : ∀ i, Raw (C i) (α → P)}
    {γ : ∀ i, α → Pigment V (a i).Y}
    (hc : b.Coded a γ) (Z : (U.ranked C).cat) :
    (b.left Z).Coded (fun i => (a i).twist (Z.rep i))
      (fun i k l => (tLeft (Z.rep i)).columns (γ i k l)) := by
  obtain ⟨c, h⟩ := hc
  exact ⟨c.twist Z, fun k l p =>
    (congrArg (tLeft Z).columns (h k l p)).trans (c.twist_cols Z p _)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
