module

public import OAI.NumberTheory.Langlands.ExplicitData.ExplicitDefs
public import OAI.NumberTheory.Langlands.FinPlace.PlacesContact
public import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
# Finite Artin explicit data

Concrete characterization at finite Galois level over ℚ. This file needs no
representation theory; `IsArtinExplicit` is intended with `χ` a character and
in that case the data will exist (uniquely).
-/

@[expose] public section
noncomputable section

open NumberField Filter

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

/-- Local log conductor contribution, from inertia contacts against a character. -/
def artinCharge (χ : Gal(K/ℚ) → ℂ) (w : FinPlace K) : ℂ :=
  ∑ g, w.contact g * (χ 1 - χ g)

variable [IsGalois ℚ K]

/-- Arithmetic Frobenius coefficient (also at ramified primes via inertia average). -/
def artinCoeff (χ : Gal(K/ℚ) → ℂ) (w : FinPlace K) (j : ℕ) : ℂ :=
  (∑ᶠ σ : w.inertia ℚ, χ ((σ : Gal(K/ℚ)) * w.arFrob ℚ ^ j)) / Nat.card (w.inertia ℚ)

/-- Specification of explicit data for an Artin representation. Each condition
holds for **all** choices of prime over the given prime (or of complex embedding). -/
structure IsArtinExplicit (χ : Gal(K/ℚ) → ℂ) (D : ExplicitData) : Prop where
  coeff {p : Nat.Primes} (w : FinPlace K) (hp : w.p = p) (j : ℕ+) :
    D.coeff (p,j) = artinCoeff χ w j
  shiftSum {φ : K →+* ℂ} {c : Gal(K/ℚ)}
      (hc : ComplexEmbedding.IsConj φ c) (f : ℂ → ℂ) :
    D.shiftSum f = (χ 1 + χ c)/2 * f 0 + (χ 1 - χ c)/2 * f 1
  neg : D.neg = 0
  logQ (w : Nat.Primes → FinPlace K) (hw : ∀ p, (w p).p = p) :
    HasSum (fun p ↦ artinCharge χ (w p)) (D.logQ : ℂ)

/-- Artin explicit data, specified on characters. -/
def artinExplicit (χ : Gal(K/ℚ) → ℂ) : ExplicitData :=
  letI : Nonempty ExplicitData := ⟨⟨0,0,0,0⟩⟩
  Classical.epsilon (IsArtinExplicit χ)

end OAI.NumberTheory.Langlands
