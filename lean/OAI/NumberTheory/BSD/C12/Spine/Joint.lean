module

public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.BSD.C12.Spine.Payload
public import OAI.NumberTheory.BSD.C07.Milestone
public import OAI.NumberTheory.BSD.C09.Vol.Full

/-!
# Through the mesh upgrade

We arrive at a player, still in a dense trimmed system.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C12

/-- Intermediate milestone: player and payload in a common system. -/
def Joint [RFClosed] (X : Case) : Prop :=
  ∃ (S : ArithSys) (G : PhaseGroup) (p : C07.Payload S X.E G)
    (h : p.r.IsLawful) (w : C09.Player (p.deck h)),
    S.Tests ∧ S.A.Dense ∧ S.A.Trimmed ∧
    w.Full ∧ w.N.a = X.a

class Play [RFClosed] : Prop where
  step (X : Case) : AnalyticInput X.E X.a → C07.Milestone X → Joint X

end OAI.NumberTheory.BSD.C12
