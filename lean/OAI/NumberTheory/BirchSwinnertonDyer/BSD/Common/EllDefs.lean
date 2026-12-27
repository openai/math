module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic

/-!
# Elliptic curves

An elliptic curve over a field is an abelian variety of dimension one.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- Elliptic curves (intrinsic formulation). -/
structure EC (K : Type) [Field K] extends AV K where
  dim_eq_one : toAV.dim = 1

instance {K : Type} [Field K] : Coe (EC K) (AV K) := ⟨EC.toAV⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
