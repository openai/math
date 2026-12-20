module

public import OAI.NumberTheory.BSD.Case
public import OAI.NumberTheory.BSD.Central.Arith.Tests
public import OAI.NumberTheory.BSD.C04.Packet.Sys

@[expose] public section

namespace OAI.NumberTheory.BSD.C04
open RankCircuits.EC

variable [RFClosed]

def Rich (S : ArithSys) (E : Geo) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∃ W : PacketSys S E (Fin n), W.Valid .full 1 K

def Milestone (X : Case) : Prop :=
  ∀ M : Geo, ∃ S : ArithSys, S.A.Dense ∧ S.A.Trimmed ∧ S.Tests ∧ Rich S X.E ∧ Rich S M

end OAI.NumberTheory.BSD.C04
