module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Skein
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Exp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Exp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Band Module
open scoped TensorProduct Topology

namespace Coord
variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

variable [IsModuleTopology ℚ_[p] V] {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

lemma exp_ignite (a : R) : c.exp a = c.ignite a := by
  rfl

lemma exp_skein (a r : R) (x) :
    c.exp a (r ⊗ₜ c.flag x) = (c.cube a 0).q1 (c.leadZ a (r ⊗ₜ x)) := by
  rw [exp_ignite,ignite_tmul]

end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
