module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Construct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Law.Recovery


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

/-- Simultaneous representation of the depths in a probability L¹. -/
theorem Scores.construct {E : Type*} [CostSpace E] (S : Scores E) :
    ∃ C : Casting, Nonempty (Record S C) := by
  exact S.construct_impl

/-- The local-shift law. -/
theorem Casting.Law.literal {C : Casting} (h : C.Law) : C.Literal := by
  exact h.literal_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
