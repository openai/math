module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Trio.Melodic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP.Finish

/-!
# Existence of a finite free cube model (CY-Free)

The quasi-isomorphism in `cube_melodic` goes from a complex with chosen finite
bases to `c.cube a w`. This gives a single model over the Banach coefficient
algebra, which `quasi_specialize` lets us use at different parameter values.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord

open Common Common.Hodge

variable {p : Nat.Primes} {R : Type}
  [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  [NormOneClass R]
  {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V] (c : Coord V)
  {a w : R}

/-- Given integral coordinates and parameters, the cube has a finite
free model whose charge (negative Euler characteristic) is dim V. -/
theorem cube_melodic (hc : c.Integral) (ha : IsUnit a) (hw : ‖w‖ < 1) :
    (c.cube a w).Melodic (Fintype.card c.ι) := by
  exact CP.cube_melodic (R := ⟨R⟩) c hc ha hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
