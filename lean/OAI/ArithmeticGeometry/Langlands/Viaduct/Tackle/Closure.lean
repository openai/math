module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Modification
import OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle.Braid

/-!
# The arithmetic modification API (unconditional)
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle

theorem modification : Carrier.Modification := by
  constructor
  intro R _ P h
  let : Fact P.Valid := ⟨h⟩
  exact ⟨stamp P, sound P⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle
