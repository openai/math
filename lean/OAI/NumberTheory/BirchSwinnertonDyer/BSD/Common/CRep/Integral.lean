module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.IntegralImpl.IntegralImpl

/-!
# Integral consequences of cup duality

Lattice coefficients and perfect pairing into a cyclotomic lattice.
UCT yields length formulas. To check perfection on free parts, one
can match any reduced functional at finite level, hence integrally
by compatibility and completion.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
namespace CRep

open _root_.CategoryTheory CategoryTheory Function
variable {p : Nat.Primes}

section Local
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
  {M N T : CRep ℤ_[p] (GalAbs F)}
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
  [IsModuleTopology ℤ_[p] N] [Module.Finite ℤ_[p] N] [Module.IsTorsionFree ℤ_[p] N]
  [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]

lemma IsCyclP.two (h : T.IsCyclP) :
    Nonempty ((T.H 2) ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  exact IntegralImpl.two h

lemma Pair.localPT (P : Pair M N T) (h : T.IsCyclP) (e : Bijective P.map) :
    Link p (M.H 0) M.H1 (M.H 2) N.H1 (N.H 2) P.cup := by
  exact IntegralImpl.localPT P h e

end Local

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}

lemma IsCyclP.one_place {T : CRep ℤ_[p] (GalAbs K)}
    [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    (h : T.IsCyclP) (r : Ref K) (v : FPlace K) (x : T.H 2)
    (h0 : ∀ w : FPlace K, w ≠ v → T.restH (r.loc (.finite w)) 2 x = 0) :
    T.restH (r.loc (.finite v)) 2 x = 0 := by
  exact IntegralImpl.one_place h r v x h0

variable {M N T : CRep ℤ_[p] (GalS K S)}
  [IsModuleTopology ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
  [IsModuleTopology ℤ_[p] N] [Module.Finite ℤ_[p] N] [Module.IsTorsionFree ℤ_[p] N]
  [IsModuleTopology ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.IsTorsionFree ℤ_[p] T]

lemma IsCyclP.three (h : T.absGal.IsCyclP) (hp : p ∈ S) (r : Ref K) :
    Nonempty ((T.Hc r 3) ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  exact IntegralImpl.three h hp r

lemma IsCyclP.bijective_toCompactAt (h : T.absGal.IsCyclP) (hp : p ∈ S)
    (r : Ref K) (v : FPlace K) (hv : v.p ∈ S) :
    Bijective (T.toCompactAt r (SPlace.finite v hv) 2) := by
  exact IntegralImpl.bijective_toCompactAt h hp r v hv

lemma Pair.globalPT (P : Pair M N T) (h : T.absGal.IsCyclP) (hp : p ∈ S)
    (e : Bijective P.map) (r : Ref K) :
    Link p (M.H 0) M.H1 (M.H 2) (N.Hc r 2) (N.Hc r 3) (P.cupC r) := by
  exact IntegralImpl.globalPT P h hp e r


end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
