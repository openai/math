module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- An auxiliary prime different from the place's residue characteristic. -/
def auxPrime (v : FPlace K) : Nat.Primes := (exists_ne v.p).choose

theorem auxPrime_ne (v : FPlace K) : auxPrime v ≠ v.p :=
  (exists_ne v.p).choose_spec

/-- Euler factors from the Tate module, in covariant convention:
characteristic polynomial of geometric Frobenius on inertia invariants of
the rational Tate module for an auxiliary ℓ different from the residue
characteristic and auxiliary embedding of ℚ_ℓ in ℂ. -/
def GS.euler (G : GS K) : Euler (FPlace K) := fun v =>
  letI := padicComplex (auxPrime v)
  frobPoly true (G.ρVC (auxPrime v)) v

/-- The classical L-function, Euler product (not its analytic continuation).
Used on `3/2 < s.re`. -/
def AV.L (A : AV K) (s : ℂ) : ℂ :=
  A.euler.L (s - 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
