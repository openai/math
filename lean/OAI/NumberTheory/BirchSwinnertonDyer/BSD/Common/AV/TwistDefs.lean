module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.DualAddHom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EndMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common.AV

variable {K : Type} [Field K]

/-- Dual of a coefficient endomorphism. -/
def dualCoeff (A : AV K) {R : Type*} [CommRing R] :
    R ⊗[ℤ] End A.toGS →ₗ[R] R ⊗[ℤ] End A.dual.toGS :=
  endMap (A.dualAddHom A)

variable [NumberField K] [Places K] {T : Type*} [AddCommGroup T] [Module ℂ T]

/-- Euler product for an Artin twist on an idempotent summand. Here τ is given as
a representation of the absolute Galois group. For a finite Galois group inflate first
(e.g. via `τ.pull (GalAbs.quotient i).toMonoidHom`). -/
def twistEuler (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS) (τ : Representation ℂ (GalAbs K) T) :
    Euler (FPlace K) := fun v =>
  letI := padicComplex (auxPrime v)
  frobPoly (V := (LinearMap.range (A.dual.actVpC (auxPrime v) (A.dualCoeff e))) ⊗[ℂ] T)
    true ((A.dual.projρVC (auxPrime v) (A.dualCoeff e)).tprod τ) v

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
