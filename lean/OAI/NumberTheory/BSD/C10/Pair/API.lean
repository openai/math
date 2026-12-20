module
public import OAI.NumberTheory.BSD.C10.Pair.OK
public import OAI.NumberTheory.BSD.C10.Sec.ActualAPI

/-!
# Existence of pair seed
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

class PairAPI : Prop where
  pairSeed {G : PhaseGroup} {D : Deck G} (A : Actual D) [A.Full] {ε : ℝ} (h : 0 < ε) :
    ∃ d : PairSeed A.engine, d.OK ε

namespace Actual
export PairAPI (pairSeed)
end Actual

end OAI.NumberTheory.BSD.C10
