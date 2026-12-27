module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bouquet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Ripe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Principle

/-!
# Joint inputs for the bouquet arguments
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

theorem workshop : Workshop := by
  exact ⟨from_middle POend.Middle.principle, fun h _ _ _ X hx => piece_ripe h X hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
