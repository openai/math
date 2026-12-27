module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.StatementsP8FluteGallery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

/-!
# Two-dimensional realizations

The Galois representation characterized by its good Euler factors.
We will prove unconditional existence for weight-two eigenforms, as
well as attachment via actual abelian varieties (and the theorem
on orders).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open Filter CategoryTheory Abelian Trace
open scoped TensorProduct

/-- The summand in H¹ for a projector. -/
def Summand {K : Type} [Field K] (A : Points K) (e : A.Coeff)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois K)) : Prop :=
  ∃ (H : H1 A ℓ) (p : _) (_ : H.Pullback p)
    (r : Representation ℂ (Galois K) (LinearMap.range (p e))),
      Restricted H.ρ r ∧ V.Iso (.of r)

variable (a b : ℕ → ℂ)

open Polynomial in
def Good (V : Rho (Galois ℚ)) (v : FinitePrime ℚ) : Prop :=
  ∀ w : Prolong v,
    (∀ g, w.Inertia g → V.ρ g = 1) ∧
    ∀ g, w.Arithmetic g →
      (V.ρ g⁻¹).charpoly = X^2 - C (a (q v)) * X + C (q v * b (q v))

/-- The ℓ-adic realization, specified up to isomorphism.
Continuity convention `Weak`; this also recognizes e.g. a
continuous semisimple realization over ℚℓ-bar, using ℂ as a
model of that algebraic closure. -/
structure Rep (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois ℚ)) : Prop where
  semisimple : V.Semisimple
  entries (x : V) (f : V →ₗ[ℂ] ℂ) : Weak ℓ (fun g => f (V.ρ g x))
  good : ∀ᶠ v in cofinite, Good a b V v

/-- Attachment condition for a summand, only requiring
the good factors off a finite set. -/
def Attached (A : Points ℚ) (e : A.Coeff) : Prop :=
  ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ∃ V, Summand A e ℓ V ∧ ∀ᶠ v in cofinite, Good a b V v

def Restricts {K : Type} [Field K] (r : Galois K →* Galois ℚ) : Prop :=
  ∃ i : AlgebraicClosure ℚ →+* AlgebraicClosure K, ∀ g x, g (i x) = i (r g x)

/-- The Euler product after base change and twisting. -/
def IsTwist {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField K]
    (τ : Rho Gal(F/K)) (D : EulerProduct K) : Prop :=
  ∀ r, Restricts r →
  ∀ π, Restriction π →
  ∀ (v) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v →
    ∀ V, Rep a b ℓ V →
      IsFactor v ((V.pull r).tprod (τ.pull π)).ρ (D v)

def over {K : Type} [Field K] (A : Points K) (F : Type) [Field F] [Algebra K F] :
    A.Coeff →ₐ[ℂ] (A.over F).Coeff :=
  Algebra.TensorProduct.map (.id ℂ ℂ)
    (RingHom.toIntAlgHom
      ⟨⟨⟨fun f => Points.Hom.bc f _, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩)

/-- The theorem per attachment. In `match_twist` apply
`P8.Artin` directly to get existence/uniqueness, holomorphy at 1,
and the order formula. -/
structure Note (N : ℕ) (A : Points ℚ) (e : A.Coeff) : Prop where
  exists_rep (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : ∃ V, Rep a b ℓ V
  unique (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V W) : Rep a b ℓ V → Rep a b ℓ W → V.Iso W
  equivalence (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V) : Rep a b ℓ V ↔ Summand A e ℓ V
  full (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V) :
    Rep a b ℓ V → V.dim = 2 ∧ ∀ v, ¬ q v ∣ ℓ.val * N → Good a b V v
  bc (K : Type) [Field K] [NumberField K] :
    (A.over K).IsAV ∧ IsIdempotentElem (over A K e) ∧
    ∃ r : Galois K →* Galois ℚ, Restricts r
  match_twist {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F] (τ : Rho Gal(F/K)) (D) :
    IsTwist a b τ D ↔ IsArtin (A.over K) (over A K e) τ.ρ D

/-- Trivial representation over the trivial extension. -/
abbrev unit (K : Type) [Field K] := Rho.triv Gal(K/K)

/-- Coefficient-field decomposition of any abelian variety. -/
structure Scale {k : Type} [Field k] [NumberField k] (A : Points k)
    {E : Type} [Field E] [CharZero E] (ρ : E →ₐ[ℚ] ℚ ⊗[ℤ] End A) : Prop where
  split : ∃! e, Gallery ρ e
  trivial (e) : Gallery ρ e → ∀ σ,
    multiplicity A (e σ) (unit k).ρ * Module.finrank ℚ E = A.rank
  symmetry (e) : Gallery ρ e →
    ∀ (ω : ℂ ≃+* ℂ) (σ σ' : E →ₐ[ℚ] ℂ), (∀ x, σ' x = ω (σ x)) →
    ∀ {K F : Type} [Field K] [NumberField K] [Algebra k K]
      [Field F] [NumberField F] [Algebra K F] [IsGalois K F] (τ τ' : Rho Gal(F/K)),
        (∀ g, τ'.char g = ω (τ.char g)) →
          multiplicity (A.over K) (over A K (e σ')) τ'.ρ =
            multiplicity (A.over K) (over A K (e σ)) τ.ρ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
