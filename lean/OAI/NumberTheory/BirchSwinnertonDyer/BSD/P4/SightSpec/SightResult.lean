module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OriginTrace

/-!
# Existence of coherent presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

lemma SightSpec.exists_valid (C : Context) :
    ∃ d : SightSpec.Data C, d.Valid := by
  exact SightSpec.origin_trace C

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
