module

public import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.Ram.ContactSum

/-!
# Local contact sum law: closure
-/

public section

namespace OAI.NumberTheory.Langlands

theorem localContactSum : LocalContactSum := by
  constructor
  intro F K _ _ _ _ _ _ _ _ _ _
  exact Ram.sum_contactR F K

end OAI.NumberTheory.Langlands
