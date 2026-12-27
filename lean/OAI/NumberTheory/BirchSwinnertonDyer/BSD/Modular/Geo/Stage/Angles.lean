module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Spokes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage.AnglesProof

/-!
# Angles theorem: reduction behavior at Gauss vertices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

namespace Stage

theorem angles {q : Nat.Primes} (s : Stage q) : Spokes s := by
  exact s.angles_proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Stage
