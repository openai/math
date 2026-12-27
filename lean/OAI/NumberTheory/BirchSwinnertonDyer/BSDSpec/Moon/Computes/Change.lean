module
public import OAI.NumberTheory.BirchSwinnertonDyer.Iso
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.NumberTheory.BirchSwinnertonDyer.ScreenAPI

/-! # Change of base field -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Computes

open CategoryTheory Limits AlgebraicGeometry
open scoped BSDSpec.Abelian
open BSDSpec.Trace

variable {K L : Type} [Field K] [Field L] [Countable K] [Countable L]
  {w : ℕ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {X : Scheme.{0}} {f : X ⟶ Spec (.of K)} [IsProper f]
  {V : Rho (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)}

/-- A representation giving cohomology continues to do so
when extending the base field. -/
lemma baseChange (h : Computes f w ℓ V) (hne : ringChar K ≠ ℓ.val)
    (i : K →+* L) (j : AlgebraicClosure K →+* AlgebraicClosure L)
    (r : (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) →*
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
    (hj : ∀ x, j (algebraMap K _ x) = algebraMap L _ (i x))
    (hr : ∀ σ x, j (r σ x) = σ (j x)) :
    Computes (pullback.snd f (Spec.map (CommRingCat.ofHom i))) w ℓ (V.pull r) := by
  exact baseChange_impl h hne i j r hj hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Computes
