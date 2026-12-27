module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frob

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Corner
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianProjective
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite

/-! # Simultaneous projection: proof -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.ProjectedImpl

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
  let B (i) := (hA i).av
  let e' (i) := coeffEquiv (B i).toGS (e i)
  refine ⟨fun i => .of ((B i).projρVC ℓ (e' i)),
    fun i => corner_semi (B i).toGS ℓ (e i),
    fun i j => corner_eq (B i).toGS (B j).toGS ℓ (e i) (e j),
    fun i v hℓ => ?_⟩
  have h := (isProj_iff (B i) (e i) (he i) (D i)).mp (hD i)
  rw [h, ofCovariant_apply]
  exact congrArg (fun P : ℂ[X] => P.reverse.comp (C (v.q : ℂ) * X))
    ((B i).eulerCompatible.proj_eq_frobPoly ((he i).map (coeffEquiv (B i).toGS)) v ℓ hℓ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.ProjectedImpl
