module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob
public import OAI.NumberTheory.BirchSwinnertonDyer.WeilCoind
public import Mathlib.Algebra.Polynomial.Expand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerImpl.EulerImpl

/-!
# Induction formula for Euler factors
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.Representation Representation

instance {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (GalAbs.restrict i).toMonoidHom.range.FiniteIndex := by
  have := (GalAbs.cosetEquiv i).finite_iff.mpr inferInstance
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr this

instance {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (GalAbs.restrict i : GalAbs L →* GalAbs K).range.FiniteIndex :=
  inferInstanceAs (GalAbs.restrict i).toMonoidHom.range.FiniteIndex

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]
    {k V : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (geo : Bool) (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (ρ : Representation k (GalAbs L) V) (v : FPlace K)

/-- Without excluding ramified primes, for arithmetic or geometric Frobenius. -/
theorem frobPoly_coind :
    frobPoly geo (coind (GalAbs.restrict i).toMonoidHom ρ) v =
      ∏ w : {w : FPlace L // w.below K = v},
        (frobPoly geo ρ w.val).expand k (w.val.inertiaDeg K) := by
  exact EulerImpl.frobPoly_coind geo i ρ v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
