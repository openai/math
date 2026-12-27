module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Three89.Three89
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.EllipticCounts
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Conductor for elliptic Taylor coefficients

Recognize the parameter also by its definition via ramification,
rather than just via the functional equation.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Elliptic MeasureTheory
open scoped Classical

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

variable (E : WeierstrassCurve ℚ)
variable (p : Nat.Primes)

/-- Lower ramification groups at a finite layer. For i=0, inertia. -/
def lower
    (F : FiniteGaloisIntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) (i : ℕ) :
    Set Gal(F/ℚ_[p]) :=
  let ν := fun x : F => spectralNorm ℚ_[p] (AlgebraicClosure ℚ_[p]) x
  {σ | ∀ x : F, ν x ≤ 1 → ∃ y : F, ν y < 1 ∧ ν (σ x - x) ≤ (ν y)^(i+1)}

/-- Upper ramification groups, on u > −1. -/
def upper (u : ℝ) : Set (Elliptic.Gamma ℚ_[p]) :=
  {σ | ∀ F : FiniteGaloisIntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
    let d := fun i => Nat.card (lower p F i)
    σ.restrictNormalHom F ∈ lower p F (sInf {i | u ≤
      ∑ j ∈ Finset.range i, (d (j+1) : ℝ) / d 0})}

/-- Image of the upper-group-fixed Tate module on the first layer. -/
def liftable (ℓ : Nat.Primes) (u : ℝ) :
    Set (Points E (AlgebraicClosure ℚ_[p])) :=
  {x | ∃ y : ℕ → Points E (AlgebraicClosure ℚ_[p]), y 0 = 0 ∧ y 1 = x ∧
    ∀ n, ℓ.val • y (n+1) = y n ∧ ∀ σ ∈ upper p u, act ℚ_[p] σ (y n) = y n}

/-- Recovers conductor via upper ramification and codimension
on the Tate module; same dimension function for all ℓ ≠ p. -/
def Conductor (N : ℕ) : Prop :=
  0 < N ∧ ∀ p : Nat.Primes, ∃ d : ℝ → ℕ,
    (∀ ℓ : Nat.Primes, ℓ ≠ p →
      ∀ u, -1 < u → Nat.card (liftable E p ℓ u) = ℓ.val ^ d u) ∧
    IntegrableOn (fun u => (2 : ℝ) - d u) (Set.Ioi (-1)) ∧
    (N.factorization p.val : ℝ) = ∫ u in Set.Ioi (-1 : ℝ), (2 : ℝ) - d u

/-- Identification; also ties the row to the concrete conductor-389 example. -/
def ConductorResult : Prop :=
  (∀ E P, Records E P → Conductor E P.N) ∧
  (∀ E : WeierstrassCurve ℚ, E.IsElliptic → Minimal E →
    ∀ W : WeierstrassCurve ℤ, W.baseChange ℚ = E → ∀ p ℓ : Nat.Primes, ℓ ≠ p →
      Nat.card (liftable E p ℓ 0) = ℓ.val ^ (pointPolynomial W p).natDegree) ∧
  (∀ P, Records Three89.E P → P.N = 389 ∧ P.r = 2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
