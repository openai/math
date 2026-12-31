module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Passport
import OAI.NumberTheory.Langlands.BlochKato.World.Booth.VisaClosure

/-!
Closure point for descent (`Passport`).
-/

namespace OAI.NumberTheory.Langlands.BlochKato

public theorem World.Booth.passport : World.Booth.Passport := by
  exact World.Booth.passportAll.2

end OAI.NumberTheory.Langlands.BlochKato
