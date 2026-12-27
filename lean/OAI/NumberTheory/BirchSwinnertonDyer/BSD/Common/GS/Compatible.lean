module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjDefs

/-!
# Interface for compatibility and weights

`G.EulerCompatible b` is a package of properties of the local data as
needed downstream; `b` bounds log root modulus to base q, e.g. -1/2.
See also the crystalline interface.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

/-- Compatibility and weights for the Tate-module Euler product and
its idempotent projections (away from ℓ = residue characteristic). -/
structure GS.EulerCompatible (G : GS K) (b : ℝ) : Prop where
  /-- Independence of auxiliary prime and embedding. -/
  eq_frobPoly (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) :
    G.euler v = frobPoly true (G.ρVC ℓ) v
  eq_map_frobPoly (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) :
    G.euler v = (frobPoly true (G.ρV ℓ) v).map (algebraMap ℚ_[ℓ] ℂ)
  rational (v : FPlace K) :
    ∃ P : Polynomial ℚ, G.euler v = P.map (algebraMap ℚ ℂ)
  isReal : G.euler.IsReal
  root_integral (v : FPlace K) {x : ℂ} (h : x ∈ (G.euler v).roots) :
    IsIntegral ℤ ((v.q : ℂ) * x)
  weight (v : FPlace K) {x : ℂ} (h : x ∈ (G.euler v).roots) :
    ‖x‖ = (Real.sqrt v.q)⁻¹ ∨ ‖x‖ = (v.q : ℝ)⁻¹
  good : G.euler.Good b
  /-- Mixed traces: independence. -/
  mixed_eq (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) (n : ℕ) :
    G.mixedTrace v n = G.traceVpCI ℓ v n
  mixed_eq_map (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p)
      (n : ℕ) (u : End G) :
    G.mixedTrace v n ((1 : ℂ) ⊗ₜ u) =
      algebraMap ℚ_[ℓ] ℂ (G.traceVpI ℓ v n ((1 : ℚ_[ℓ]) ⊗ₜ u))
  mixed_rat (v : FPlace K) (n : ℕ) (u : End G) :
    ∃ q : ℚ, G.mixedTrace v n ((1 : ℂ) ⊗ₜ u) = q
  /-- Projected Euler products. -/
  proj_one : G.projEuler 1 = G.euler
  proj_eq_frobPoly {e : ℂ ⊗[ℤ] End G} (he : IsIdempotentElem e)
      (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) :
    G.projEuler e v = frobPoly true (G.projρVC ℓ e) v
  proj_tr {e : ℂ ⊗[ℤ] End G} (he : IsIdempotentElem e)
      (v : FPlace K) (n : ℕ) :
    (G.projEuler e).tr v n = G.mixedTrace v n e
  proj_dvd {e : ℂ ⊗[ℤ] End G} (he : IsIdempotentElem e)
      (v : FPlace K) :
    G.projEuler e v ∣ G.euler v
  proj_good {e : ℂ ⊗[ℤ] End G} (he : IsIdempotentElem e) :
    (G.projEuler e).Good b
  proj_algebraic {e : ℂ ⊗[ℤ] End G} (he : IsIdempotentElem e)
      (v : FPlace K) (i : ℕ) :
    IsAlgebraic ℚ ((G.projEuler e v).coeff i)
  proj_map {e : ℂ ⊗[ℤ] End G} (he : IsIdempotentElem e)
      (v : FPlace K) (σ : ℂ →+* ℂ) :
    (G.projEuler e v).map σ =
      G.projEuler (TensorProduct.map σ.toIntAlgHom.toLinearMap LinearMap.id e) v

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
