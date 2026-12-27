module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadPulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Spread

/-!
# Approximation and specialization (goal statements)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

/-- Smooth proper model away from some d: version for a whole family of specializations.
E.g., S→T can be a completion valuation ring → completion field of a number field. -/
def AwayGoal : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] {K : Type} [Field K]
    [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [Smooth f] [IsProper f],
  ∃ d : R, d ≠ 0 ∧
    ∀ {S T : Type} [CommRing S] [CommRing T]
      (a : K →+* T) (b : S →+* T) (c : R →+* S),
    a.comp (algebraMap R K) = b.comp c → IsUnit (c d) →
    ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of S)),
      Smooth g ∧ IsProper g ∧ SamePull f (spm a) g (spm b)

/-- If smooth proper families over R and over S have isomorphic pullbacks over T, we can
descend the second family and isomorphism to subrings of S and T with sufficiently many
elements. (Only the existence of an isomorphism is stated.) -/
def ApproxGoal : Prop :=
  ∀ {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {X Y : Scheme.{0}} {f : X ⟶ Spec (.of R)} [Smooth f] [IsProper f]
    {g : Y ⟶ Spec (.of S)} [Smooth g] [IsProper g] {a : R →+* T} {b : S →+* T},
  SamePull f (spm a) g (spm b) →
  ∃ (s : Set S) (t : Set T), s.Finite ∧ t.Finite ∧
    ∀ {S₀ T₀ : Type} [CommRing S₀] [CommRing T₀] (a₀ : R →+* T₀) (b₀ : S₀ →+* T₀)
      (i : S₀ →+* S) (j : T₀ →+* T),
    Function.Injective i → Function.Injective j → j.comp a₀ = a →
    j.comp b₀ = b.comp i → s ⊆ Set.range i → t ⊆ Set.range j →
    ∃ (Y₀ : Scheme.{0}) (g₀ : Y₀ ⟶ Spec (.of S₀)), Smooth g₀ ∧ IsProper g₀ ∧
      Pulls g (spm i) g₀ ∧ SamePull f (spm a₀) g₀ (spm b₀)

open Abelian Trace

/-- Specialization of cohomology, absolute inertia and lifted Frobenius.
Works even for base a normal noetherian domain with countable fraction field. -/
def SpecializeGoal : Prop :=
  ∀ {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    {k : Type} [Field k] [Countable k] [Algebra R k] [IsFractionRing R k]
    {X Y : Scheme.{0}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of R)}
    [Smooth g] [IsProper g]
    {L : Type} [Field L] [Finite L] {a : R →+* L}
    {Z : Scheme.{0}} {h : Z ⟶ Spec (.of L)}
    {w : ℕ} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : Rho (Galois k)} {W : Rho (Galois L)},
    Pulls f (spm (algebraMap R k)) g → Pulls h (spm a) g → ringChar L ≠ ℓ.val →
    Computes f w ℓ V → Computes h w ℓ W →
    Unram (spm (algebraMap R k)) V (spm a default) ∧
    ∀ σ, Lift (spm (algebraMap R k)) (spm a default) (Nat.card L) σ →
      ∀ ϕ, GeometricFrob ϕ →
        Conjugate V σ W ϕ

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
