module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Scene

/-!
# Trace expansion through H², and comparison of H¹
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff

open AlgebraicGeometry CategoryTheory Filter
open BSDSpec BSDSpec.Tariff BSDSpec.Moon BSDSpec.Trace BSDSpec.Abelian
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

def expansion (F : Frame K) (H1 H2 : Rho (Galois K)) (v : F.V) : ℂ :=
  1 - H1.char (F.frob v)⁻¹ / F.q v + H2.char (F.frob v)⁻¹ / (F.q v : ℂ)^2

/-- Use with an extra piece of information on H². -/
def Expands (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (f : X ⟶ Spec (.of K)) (δ : FinitePrime K → ℂ)
    (extra : Rho (Galois K) → Prop) : Prop :=
  (∀ i, ∃ H, Computes f i ℓ H) ∧
  ∀ H1 H2, Computes f 1 ℓ H1 → Computes f 2 ℓ H2 →
    IsPure F ℓ ⊥ 2 H2.dual ∧
    (fun v => δ (F.index v) - expansion F H1 H2 v) =O[cofinite] fine F ∧
    extra H2

structure TraceStep (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Prop where
  complete {d} (Z : Complete K d) :
    Expands F ℓ Z.variety (fun v => density d Z.model v) fun H =>
      d = 1 → ∀ᶠ v in cofinite, H.char (F.frob v)⁻¹ / F.q v = 1
  abelian {A : Points K} (a : A.Model) : AVModel a →
    Expands F ℓ a.obj.hom (fun v => A.normalized v 1) fun H =>
      ∀ᶠ v in cofinite, H.char (F.frob v)⁻¹ / F.q v = Moment.term .alt A A (F.index v)

def PicStep : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {d : ℕ} (Z : Complete K d) {A : Points K} (a : A.Model)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] {V W : Rho (Galois K)},
    AVModel a → Parallel Z.variety a.obj.hom →
    Computes Z.variety 1 ℓ V → Computes a.obj.hom 1 ℓ W → V.Iso W

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff
