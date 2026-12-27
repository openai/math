module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate

/-!
# Determinant of cohomology, middle degree frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
  {V : CRep ℚ_[p] G}

/-- Signed valuation in det⁻¹ (bigger for smaller vectors).

Intended for a basis of rational H¹ of a local rep, with H⁰ and H²
rationally zero. Using concretely `H1`; with `H 1` convert by `h1Equiv`.
-/
def ZLattice.tau (L : V.ZLattice p) {ι : Type} (u : ι → V.H1) : ℤ :=
  ZWeight.weight p L.inc.H1 u - alog p (L.T.H 2)

end BSD.Common.CRep

namespace BSD.Common.CRep

variable {p : Nat.Primes} {K : Type} [Field K]
  {V : CRep ℚ_[p] (GalAbs K)} [ContinuousSMul ℚ_[p] V]

abbrev SHom.tateTwist
    {T : CRep ℤ_[p] (GalAbs K)} [ContinuousSMul ℤ_[p] T]
    (f : SHom (algebraMap ℤ_[p] ℚ_[p]) T V) (n : ℤ) :
    SHom (algebraMap ℤ_[p] ℚ_[p]) (T.tateTwist p n) (V.tateTwist p n) where
  hom := f.hom
  cont := f.cont
  comm g x := by
    rw [tateTwist_ρ, tateTwist_ρ, LinearMap.map_smulₛₗ, tateChar_apply, tateChar_apply,
      f.comm]
    rfl

abbrev ZLattice.tateTwist (L : V.ZLattice p) (n : ℤ) : (V.tateTwist p n).ZLattice p where
  T := L.T.tateTwist p n
  inc := L.inc.tateTwist n
  injective := L.injective
  span := L.span

end BSD.Common.CRep

end OAI.NumberTheory.BirchSwinnertonDyer
