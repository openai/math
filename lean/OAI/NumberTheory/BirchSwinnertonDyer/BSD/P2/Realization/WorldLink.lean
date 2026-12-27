module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Statement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor

/-!
Access to a link to a joint package for any realization in
the class. We drop the geometric admission and sharpness
conclusions to trim imports here.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public theorem linked (R : Realization) [R.World] :
    ∃ (u : Factorial) (J : Joint u),
      R.jetFilter = u.u ∧ Nonempty (R.Link J.W J.j) := by
  obtain ⟨u,J,_,h⟩ := R.linked_full; exact ⟨u,J,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
