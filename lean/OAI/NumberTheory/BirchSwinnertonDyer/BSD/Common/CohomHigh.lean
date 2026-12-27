module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible

/-!
# The high-degree and finiteness statements
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

/-- Finiteness for ordinary cohomology and high-degree vanishings, as used
in the proof of compact-support duality. -/
structure High : Prop where
  finite_local (F : Type) [NontriviallyNormedField F] [LocalFld F]
    (M : CRep ℤ (GalAbs F)) [DiscreteTopology M] [Finite M] (i : ℤ) : Finite (M.H i)
  vanish_local (F : Type) [NontriviallyNormedField F] [LocalFld F]
    (M : CRep ℤ (GalAbs F)) [DiscreteTopology M] [Finite M]
    (i : ℤ) (hi : 2 < i) : Subsingleton (M.H i)
  finite_global (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes)
    (M : CRep ℤ (GalS K S)) [DiscreteTopology M]
    (h : Admissible S M) (i : ℤ) : Finite (M.H i)
  bijective (K : Type) [Field K] [NumberField K] [Places K]
    (S : Finset Nat.Primes)
    (M : CRep ℤ (GalS K S)) [DiscreteTopology M]
    (h : Admissible S M) (r : Ref K) (i : ℤ) (hi : 2 < i) :
    Function.Bijective (HomologicalComplex.homologyMap (M.locMap r) i).hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
