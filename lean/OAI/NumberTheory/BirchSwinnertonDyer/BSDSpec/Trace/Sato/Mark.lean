module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Sato–Tate specification: the common basis

Common Betti lattice in period coordinates, used for the ℓ-adic **homological**
representations. The exponential fixes its comparison with each Tate module.
We include an alternating form with cyclotomic similitudes. The case of the
Weil pairing of any given polarization is intended, but the hypotheses
on the form are just for linear algebra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Abelian Matrix

set_option autoImplicit false

/-- Choice of ℓ-adic realization into ℂ. -/
structure View where
  ℓ : Nat.Primes
  alg : Algebra ℚ_[ℓ] ℂ

attribute [scoped instance] View.alg

/-- Scalar extension map from ℤℓ. -/
def View.z (v : View) : ℤ_[v.ℓ] →+* ℂ :=
  (algebraMap ℚ_[v.ℓ] ℂ).comp (algebraMap ℤ_[v.ℓ] ℚ_[v.ℓ])

variable {K : Type} [Field K] [Algebra K ℂ]

/-- Marking at an embedding η extending the chosen embedding of K.
We use columns; ℓ-adic matrices here are integral.

`linear` expresses ℤℓ-linearity by the scalar formula at layer r,
where the torsion point is killed by ℓ^r.
`endpoint` fixes comparison on each period-basis vector. -/
structure Mark (A : Points K) (η : AlgebraicClosure K →ₐ[K] ℂ) where
  d : ℕ
  b : A.LieBasis d
  periods : InfData ℂ b
  t (ℓ : Nat.Primes) : (Fin periods.n → ℤ_[ℓ]) ≃+ tate A ℓ
  linear (ℓ : Nat.Primes) (a : ℤ_[ℓ]) (x) (r : ℕ) :
    (t ℓ (a • x)).val r = (a.toZModPow r).val • (t ℓ x).val r
  endpoint (ℓ) (i) (r : ℕ) :
    A.map η.toRingHom η.comp_algebraMap ((t ℓ (Pi.single i 1)).val r) =
      periods.exp (((ℓ.val : ℂ) ^ r)⁻¹ • periods.P i)
  rhoZ (ℓ : Nat.Primes) : Galois K →* GL (Fin periods.n) ℤ_[ℓ]
  action (ℓ g x) :
    t ℓ ((rhoZ ℓ g).val *ᵥ x) = onTate (A.act g) (t ℓ x)
  form : Matrix (Fin periods.n) (Fin periods.n) ℤ
  skew : formᵀ = -form
  nondeg : form.det ≠ 0
  simil (ℓ : Nat.Primes) (g) :
    let P := form.map (Int.castRingHom ℤ_[ℓ])
    (rhoZ ℓ g).valᵀ * P * (rhoZ ℓ g).val =
      (cyclotomicCharacter _ ℓ g.toRingEquiv).val • P

namespace Mark
variable {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ} (M : Mark A η)

abbrev n : ℕ := M.periods.n

def rho (v : View) : Galois K →* GL (Fin M.n) ℂ :=
  (GeneralLinearGroup.map v.z).comp (M.rhoZ v.ℓ)

def formC : Matrix (Fin M.n) (Fin M.n) ℂ :=
  M.form.map (Int.castRingHom ℂ)

end Mark
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
