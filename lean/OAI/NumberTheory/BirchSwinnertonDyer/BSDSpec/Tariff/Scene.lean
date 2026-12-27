module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Feed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Etale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Match


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

open AlgebraicGeometry CategoryTheory Abelian Trace Moon

variable {K : Type} [Field K] [NumberField K]

/-- Tate twist by −1. -/
abbrev shift (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (C : Rho (Galois K)) :=
  (C.dual.twist (cyclo K ℓ)).dual

/-- Weight-two correction. -/
def correction (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (HA HZ CY CZ : Rho (Galois K)) :
    Invoice K
  | .alb => HA
  | .variety => HZ
  | .chargeY => shift ℓ CY
  | .chargeZ => shift ℓ CZ

def Scene (F : Framing) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (d : ℕ) (Y U : Scheme.{0}) (y : Y ⟶ base K) (Z : Complete K d)
    (j : U ⟶ Y) (k : U ⟶ Z.Z) (A : Points K) (a : A.Model),
    let s := (Set.range j)ᶜ
    let t := (Set.range k)ᶜ
    FiniteTypeZ Y →
    IsOpenImmersion j → IsOpenImmersion k →
    j ≫ y = k ≫ Z.model →
    Thin d y s → Thin d Z.model t →
    AVModel a → Parallel Z.variety a.obj.hom →
    Ready d y s ∧ Ready d Z.model t ∧
    ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
      (∃ H, Computes a.obj.hom 2 ℓ H) ∧
      (∃ H, Computes Z.variety 2 ℓ H) ∧
      ∀ HA HZ CY CZ,
        Computes a.obj.hom 2 ℓ HA →
        Computes Z.variety 2 ℓ HZ →
        Charge d y s CY →
        Charge d Z.model t CZ →
        Feed (F K) d (density d y) A ℓ (correction ℓ HA HZ CY CZ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff
