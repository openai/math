module

public import OAI.NumberTheory.BSD.C04.Packet.Sys

/-!
# Arbitrarily many marked widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06
open RankCircuits.EC

variable [RFClosed]

/-- Full marked packet systems exist in every arity, with unit factor
and a common bound independent of arity. -/
def Marked (S : ArithSys) (E : Geo) (M : MarkAlg) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (ι : Type) [Finite ι], ∃ X : PacketSys S E ι,
    X.Valid .full 1 K ∧ ∃ μ : X.Mark M, X.MarkValid μ

end OAI.NumberTheory.BSD.C06
