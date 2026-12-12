module

public import OAI.NumberTheory.ABC.Obstruction
import OAI.NumberTheory.ABC.Assembly.Reduction
import OAI.NumberTheory.ABC.Cost.Main

/-!
# The finite obstruction theorem

Combining assembly (§§5–8) with the tensor price argument (§§9–12).
-/

namespace OAI.NumberTheory.ABC

/-- Finite obstruction (§2; for the precise version see `ABC.Obstruction`). -/
public theorem finite_obstruction : FiniteObstruction :=
  Assembly.reduction Cost.no_transport

end OAI.NumberTheory.ABC
