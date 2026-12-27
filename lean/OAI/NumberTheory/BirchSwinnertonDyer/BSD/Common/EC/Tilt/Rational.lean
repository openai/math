module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt

open P6 Patch Brand CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {A E : EC ℚ} {τ σ : Branch p}

public theorem rat (τ : Branch p) (u : A.toGS ⟶ E.toGS) (hu : GS.IsIsogeny u) :
    ∃ T : Tilt A E τ τ, T.mat = u.cof.matrix ∧ ∀ x, T.f x = x := by
  obtain ⟨n,hn,v,hv,hv'⟩ := hu.bc (algebraMap ℚ (AlgebraicClosure ℚ))
  refine ⟨⟨1,u.baseChange _,?_,n,hn,v,hv,hv',?_,AlgEquiv.refl,continuous_id,?_⟩,
    u.baseChange_geoMat,fun _ => rfl⟩
  · intro g
    rw [GS.NatHom.baseChange_gal]
    exact (one_smul ℤ _).symm
  · intro q _
    change _ ∧ _ = 1 * _
    simp [ap,degree,hu.isogenous.euler_eq]
  · intro g
    change wind τ g = ((1 : ℤ) : Λ p) * _
    simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Tilt
