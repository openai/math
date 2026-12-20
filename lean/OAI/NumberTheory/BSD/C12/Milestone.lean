module

public import OAI.NumberTheory.BSD.Case
public import OAI.NumberTheory.BSD.C12.Spine.Payload
public import OAI.NumberTheory.BSD.Central.Arith.Tests
public import OAI.NumberTheory.BSD.C12.Align

@[expose] public section

namespace OAI.NumberTheory.BSD.C12

def Milestone [RFClosed] (X : Case) : Prop :=
  ∃ (S : ArithSys) (G : PhaseGroup) (p : C07.Payload S X.E G)
    (h : p.r.IsLawful) (I : Type) (s : (p.deck h).Screen I),
    S.Tests ∧ s.Goal X.E X.a

end OAI.NumberTheory.BSD.C12
