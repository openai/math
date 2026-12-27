module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Codo
public import Mathlib.RingTheory.LocalRing.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Impl

/-!
# A duality for the perfect cube

Specialized to the case needed for samples. The residue pairing in
`Coord.cube_duality` identifies the R-dual of H² with H⁰ for the Tate dual
and inverse twist. Here we take lengths.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord

open Common Common.Hodge

/-- For local principal finite coefficients and a unit twist, if H² is
finite then its length is that of H⁰ for the Tate dual and inverse twist. -/
theorem dual {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V]
    [IsModuleTopology ℚ_[p] V] (c : Coord V) (hc : c.Integral)
    {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
    [FiniteDimensional ℚ_[p] R] [IsLocalRing R] [IsPrincipalIdealRing R]
    (a b : R) (hab : a*b = 1) [Module.Finite R (c.cube a 0).H2] :
    Module.length R (c.cube a 0).H2 = Module.length R (c.codo.cube b 0).H0 := by
  exact c.dual_impl hc a b hab

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
