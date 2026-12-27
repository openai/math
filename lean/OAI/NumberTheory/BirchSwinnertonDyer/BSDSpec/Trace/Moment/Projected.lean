module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.ProjectedImpl.ProjectedImpl

/-! # Simultaneous projection -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian BSD BSD.Common Polynomial

theorem realize {K : Type} [Field K] [NumberField K] [Places K]
    {ι : Type*} (A : ι → Points K) (e : ∀ i, (A i).Coeff) (D : ι → EulerProduct K)
    (hA : ∀ i, (A i).IsAV)
    (he : ∀ i, IsIdempotentElem (e i)) (hD : ∀ i, IsProj (A i) (e i) (D i))
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    ∃ V : ι → Rho (Galois K),
      (∀ i, (V i).Semisimple) ∧
      (∀ i j, (V i).homDim (V j) = (A i).corner (A j) (e i) (e j)) ∧
      (∀ i (v : FPlace K), ℓ ≠ v.p →
        D i v.toPrime =
          (frobPoly true (V i).ρ v).reverse.comp (C (v.q : ℂ) * X)) := by
  exact ProjectedImpl.realize A e D hA he hD ℓ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
