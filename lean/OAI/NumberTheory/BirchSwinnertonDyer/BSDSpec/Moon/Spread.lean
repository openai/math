module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spectrum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonPulls
public import Mathlib.AlgebraicGeometry.Fiber


@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

open Abelian Trace

variable {k : Type} [Field k] {X Y U U' : Scheme.{0}}

/-- Finitely generated field. -/
def Fg (k : Type) [Field k] : Prop :=
  ∃ s : Set k, s.Finite ∧ Subfield.closure s = ⊤

/-- Smooth proper spread of X/k on a model of k. -/
def Spread (f : X ⟶ Spec (.of k)) (η : Spec (.of k) ⟶ U) (g : Y ⟶ U) : Prop :=
  Smooth g ∧ IsProper g ∧ Pulls f η g

/-- A (nonempty) open submodel, compatible on function fields. -/
def Submodel (η' : Spec (.of k) ⟶ U') (η : Spec (.of k) ⟶ U) : Prop :=
  Model η' ∧ ∃ i, IsOpenImmersion i ∧ η' ≫ i = η

/-- Existence of a closed embedding in T × U over U, e.g. relative projective space. -/
def Embeds (f : X ⟶ U) (T : Scheme.{0}) : Prop :=
  ∃ i : X ⟶ T ⨯ U, IsClosedImmersion i ∧ i ≫ prod.snd = f

/-- Local factors (all closed points) come from the fibers. -/
def Fibers (g : Y ⟶ U) (w : ℕ) (Λ : Factors U) : Prop :=
  ∀ x : CP U, Spectrum (k := U.residueField x) (g.fiberToSpecResidueField x) w (Λ x)

/-- Twist by an everywhere unramified Artin representation. -/
def twisted (η : Spec (.of k) ⟶ U) (τ : Rho (Galois k)) (Λ : Factors U) : Factors U :=
  fun x => ((Λ x).product (fiber η τ x)).map (fun a => a.1 * a.2)

/-- Linear conjugacy of actions by single elements. -/
def Conjugate {G H : Type} [Group G] [Group H]
    (V : Rho G) (σ : G) (W : Rho H) (ϕ : H) : Prop :=
  ∃ e : V ≃ₗ[ℂ] W, ∀ v, e (V.ρ σ v) = W.ρ ϕ (e v)

/-- Conclusions concerning an arbitrary model. -/
structure OnModel (η : Spec (.of k) ⟶ U) : Prop where
  countable : Countable k
  finite : ∀ x : CP U, Finite (U.residueField x)
  /-- A spread exists after shrinking; for projective input, use T = ℙⁿ for
  suitable n to get a projective one. If not needed, pass any dummy T. -/
  spread :
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] (T : Scheme.{0}),
      ∃ (U' : Scheme.{0}) (η' : Spec (.of k) ⟶ U') (Y : Scheme.{0}) (g : Y ⟶ U'),
        Submodel η' η ∧ Spread f η' g ∧ (FiniteTypeZ T → Embeds f T → Embeds g T)
  /-- Unique factors, good for the pole theorem. -/
  fibers :
    ∀ (Y : Scheme.{0}) (g : Y ⟶ U) [Smooth g] [IsProper g] (w : ℕ),
      (∃! Λ, Fibers g w Λ) ∧
      (∀ Λ, Fibers g w Λ → Good Λ w)
  /-- Cohomology at every ℓ ≠ char k realizes the factors. Local compatibility
  everywhere ℓ is invertible (including the full Frobenius action). -/
  compatible :
    ∀ (X Y : Scheme.{0}) (f : X ⟶ Spec (.of k)) (g : Y ⟶ U), Spread f η g →
      ∀ (w : ℕ) (Λ : Factors U), Fibers g w Λ →
      ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], ringChar k ≠ ℓ.val →
      ∀ (V : Rho (Galois k)), Computes f w ℓ V →
        Realizes η ℓ V Λ ∧
        ∀ x : CP U, ringChar (U.residueField x) ≠ ℓ.val →
          Unram η V x ∧ fiber η V x = Λ x ∧
          ∀ σ, Lift η x x.q σ →
          ∀ (W : Rho (Galois (U.residueField x))),
            Computes (K := U.residueField x) (g.fiberToSpecResidueField x) w ℓ W →
            ∀ ϕ, GeometricFrob ϕ →
              Conjugate V σ W ϕ
  /-- On some open submodel, an Artin twist is unramified. -/
  artin :
    ∀ τ : Rho (Galois k), τ.Artin →
      ∃ (U' : Scheme.{0}) (η' : Spec (.of k) ⟶ U'),
        Submodel η' η ∧ ∀ x : U', Unram η' τ x
  /-- Twisting preserves goodness, realization and local compatibility of factors. -/
  twisting :
    ∀ τ : Rho (Galois k), τ.Artin → (∀ x : CP U, Unram η τ x) →
    ∀ Λ : Factors U,
      (∀ w, Good Λ w → Good (twisted η τ Λ) w) ∧
      (∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] V,
        Realizes η ℓ V Λ → Realizes η ℓ (V.tprod τ) (twisted η τ Λ)) ∧
      (∀ (V : Rho (Galois k)) (x : CP U), Unram η V x → fiber η V x = Λ x →
        Unram η (V.tprod τ) x ∧ fiber η (V.tprod τ) x = twisted η τ Λ x)
  /-- Isomorphic generic representations give matching factors on a common dense open. -/
  matching :
    ∀ (U' : Scheme.{0}) (η' : Spec (.of k) ⟶ U'), Model η' →
    ∀ (ℓ ℓ' : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ]
      (V V' : Rho (Galois k)) (Λ : Factors U) (Λ' : Factors U'),
      Realizes η ℓ V Λ → Realizes η' ℓ' V' Λ' → V.Iso V' → Match Λ Λ'

/-- Spreads and compatible systems. -/
structure SpreadGoal : Prop where
  coeff : ∀ ℓ : Nat.Primes, Nonempty (Algebra ℚ_[ℓ] ℂ)
  /-- Existence of the representation, uniqueness, ℓ-adic continuity. -/
  cohomology :
    ∀ (k : Type) [Field k] [Countable k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f]
      (w : ℕ) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], ringChar k ≠ ℓ.val →
      (∃ V, Computes f w ℓ V) ∧
      ∀ V, Computes f w ℓ V →
        (∀ W, Computes f w ℓ W → V.Iso W) ∧
        ∀ (v : V) (c : V →ₗ[ℂ] ℂ), Weak ℓ (fun σ => c (V.ρ σ v))
  /-- Purity and integrality, with rational characteristic polynomial. -/
  finite_field :
    ∀ (k : Type) [Field k] [Finite k],
      (∃! σ : Galois k, GeometricFrob σ) ∧
      ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f] [IsProper f] (w : ℕ),
        (∃! Λ, Spectrum f w Λ) ∧
        (∀ Λ, Spectrum f w Λ → PureAt ⊥ (Nat.card k) w Λ)
  exists_model :
    ∀ (k : Type) [Field k], Fg k →
      ∃ (U : Scheme.{0}) (η : Spec (.of k) ⟶ U), Model η
  model :
    ∀ (k : Type) [Field k] (U : Scheme.{0}) (η : Spec (.of k) ⟶ U),
      Model η → OnModel η

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
