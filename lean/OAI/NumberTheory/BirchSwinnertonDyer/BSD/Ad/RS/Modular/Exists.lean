module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.ExistsProof.ExistsProof

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular
open scoped UpperHalfPlane

lemma exists_arena : ∃ (a : Arena ℍ group), ∃ frame, Law a frame := by
  exact ExistsProof.result

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular
