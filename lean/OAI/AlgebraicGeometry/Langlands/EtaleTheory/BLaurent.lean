module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Strict

/-!
# Laurent gluing API

A gluing calculation for the special fiber of the absolute normalization
of the projective line over a strictly Henselian local ring.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open IsLocalRing

/-- Laurent decomposition in a field. C overlaps the two coordinate
charts A and B on which respectively t and t⁻¹ are defined. A and B are
the integral closures. -/
structure LaurentData (R K : Type) [CommRing R] [Field K] [Algebra R K] where
  t : K
  nz : t ≠ 0
  A : Subalgebra R K
  B : Subalgebra R K
  C : Subalgebra R K
  spec_A : ∀ x : K, x ∈ A ↔ IsIntegral (Algebra.adjoin R ({t} : Set K)) x
  spec_B : ∀ x : K, x ∈ B ↔ IsIntegral (Algebra.adjoin R ({t⁻¹} : Set K)) x
  AC : A ≤ C
  BC : B ≤ C
  denom_A : ∀ x ∈ C, ∃ n : ℕ, t ^ n * x ∈ A
  denom_B : ∀ x ∈ C, ∃ n : ℕ, (t⁻¹) ^ n * x ∈ B

variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]

/-- Functions zero on special fiber, as submodule of ambient field. -/
def vanishesOnFiber (A : Subalgebra R K) : Submodule R K :=
  maximalIdeal R • A.toSubmodule

class LaurentGluing : Prop where
  /-- Compatible idempotents on the special fiber are trivial. -/
  connected {R K : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
      [Field K] [Algebra R K]
      (l : LaurentData R K) (a b : K) (ha : a ∈ l.A) (hb : b ∈ l.B)
      (ha2 : a ^ 2 - a ∈ vanishesOnFiber l.A)
      (hb2 : b ^ 2 - b ∈ vanishesOnFiber l.B)
      (hab : a - b ∈ vanishesOnFiber l.C) :
    (a ∈ vanishesOnFiber l.A ∧ b ∈ vanishesOnFiber l.B) ∨
    (a - 1 ∈ vanishesOnFiber l.A ∧ b - 1 ∈ vanishesOnFiber l.B)
  /-- Splitting of roots of unity on the special fiber. -/
  split {R K : Type} [CommRing R] [IsLocalRing R] [StrictLocal R]
      [Field K] [Algebra R K] [IsAlgClosed K]
      (l : LaurentData R K) (n : ℕ) (hn : IsUnit (n : R))
      (z : K) (hz : z ∈ l.C) (hz' : z ^ n - 1 ∈ vanishesOnFiber l.C) :
    ∃ a ∈ l.A, ∃ b ∈ l.B,
      a ^ n - 1 ∈ vanishesOnFiber l.A ∧
      b ^ n - 1 ∈ vanishesOnFiber l.B ∧
      a * b - z ∈ vanishesOnFiber l.C

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
