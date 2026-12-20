module

public import OAI.NumberTheory.BSD.Case
public import OAI.NumberTheory.BSD.Central.Arith.Tests
public import OAI.NumberTheory.BSD.C07.Payload.Defs

@[expose] public section

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]

def Milestone (X : Case) : Prop :=
  ∃ (S : ArithSys) (G : PhaseGroup),
    S.A.Dense ∧ S.A.Trimmed ∧ S.Tests ∧ Nonempty (Payload S X.E G)

end OAI.NumberTheory.BSD.C07
