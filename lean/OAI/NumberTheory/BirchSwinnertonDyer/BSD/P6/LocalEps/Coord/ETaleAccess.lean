module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Result
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

namespace Coord

open Passage Band

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

variable [IsModuleTopology ℚ_[p] V]
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

lemma et_access (w : R) (hw : ‖w‖ < 1) :
    c.et_map w hw = c.comparison w hw := by
  rfl

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
