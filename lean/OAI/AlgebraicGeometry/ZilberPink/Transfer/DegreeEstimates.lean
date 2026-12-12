module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPSlice

/-!
# Degree estimates needed for Theorem 1.1
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Analytic

namespace Family

/-- Cut out by equations of bounded degree. -/
def Cut {I : Type} (X : Set (I → ℂ)) (d : ℕ) : Prop :=
  ∃ P : Set (MvPolynomial I ℂ), (∀ p ∈ P, p.totalDegree ≤ d) ∧
    X = {x | ∀ p ∈ P, MvPolynomial.aeval x p = 0}

class DegreeEstimates where
  deg {I : Type} [Finite I] : Set (I → ℂ) → ℕ
  bezout {I : Type} [Finite I] {X : Set (I → ℂ)} {d : ℕ} :
    1 ≤ d → Cut X d → ∑ Z ∈ components X, deg Z ≤ d ^ Nat.card I
  cut {I : Type} [Finite I] {X : Set (I → ℂ)} : ZI X → ZC X → Cut X (deg X)
  section_le {I : Type} [Finite I] {X Y : Set (I → ℂ)} :
    ZI X → ZC X → Cut Y 1 → ∑ Z ∈ components (X ∩ Y), deg Z ≤ deg X
  projection {I J : Type} [Finite I] [Finite J] {X : Set (I → ℂ)} (f : J → I) :
    ZI X → ZC X → deg (zcl ((fun x => x ∘ f) '' X)) ≤ deg X
  slice_eq {I : Type} [Finite I] {X : Set (CP I)} {i : I} :
    ZI X → (slice i X).Nonempty → deg (slice i (zcl X)) = projDegree X
  proj_pos {I : Type} [Finite I] {X : Set (CP I)} :
    ZI X → 0 < projDegree X

export DegreeEstimates (deg)
