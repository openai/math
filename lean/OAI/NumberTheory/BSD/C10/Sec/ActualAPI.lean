module

public import OAI.NumberTheory.BSD.C10.Sec.Actual
public import OAI.NumberTheory.BSD.C10.Sec.Ranks
public import OAI.NumberTheory.BSD.C09.Vol.Full

public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C10

namespace Actual
variable {G : PhaseGroup} {D : Deck G}

class Full (A : Actual D) : Prop extends A.Genuine where
  playerFull (A) : A.player.Full
  engineGood (A) : A.engine.Good

export Full (playerFull engineGood)
attribute [instance] Full.playerFull Full.engineGood

end Actual

/-- Existence of a full realization over any given full setup. -/
class ActualAPI : Prop where
  realize {G : PhaseGroup} {D : Deck G} (s : Setup D) [s.player.Full] :
    ∃ rep : Representation s, (Actual.mk s rep).Full

namespace Setup
export ActualAPI (realize)
end Setup

end OAI.NumberTheory.BSD.C10
