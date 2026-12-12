module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# An affine Hurwitz lower bound

Algebraic statement used for the projection step of Theorem C.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

/-- Cotangent spaces require ≤ 1 generator. -/
def HasCyclicCotangentSpaces (A : Type*) [CommRing A] : Prop :=
  ∀ m : Ideal A, m.IsMaximal → ∃ z ∈ m, m = Ideal.span {z} ⊔ m ^ 2

section Definitions

variable (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]

/-- The image of `X`. -/
def parameter : A := algebraMap k[X] A X

variable {k}

/-- The set of points over `a`. -/
def fiber (a : k) : Set (A →ₐ[k] k) := {f | f (parameter k A) = a}

variable (k)

/-- Fibers have size bounded by the degree, with equality generically. -/
structure FiberSizes (N : ℕ) : Prop where
  finite (a : k) : (fiber A a).Finite
  bound (a : k) : (fiber A a).ncard ≤ N
  generic : ∀ᶠ a : k in cofinite, (fiber A a).ncard = N

variable {k A}

/-- The hypotheses on the degree filtration, for degree N and genus g. -/
structure DegreeFiltration (V : ℕ → Submodule k A) (N g : ℕ) : Prop where
  positive : 0 < N
  mono : Monotone V
  finite (d) : Module.Finite k (V d)
  exhaustive (x : A) : ∃ d, x ∈ V d
  one : 1 ∈ V 0
  mul {x y : A} {i j} : x ∈ V i → y ∈ V j → x * y ∈ V (i + j)
  variable_mem : parameter k A ∈ V 1
  hilbert : ∀ᶠ d in atTop, finrank k (V d) + g = N * d + 1
  generation : ∀ᶠ d in atTop, ∀ x ∈ V (d + 1), ∃ y ∈ V d, ∃ z ∈ V d, x = y + parameter k A * z

/-- Reduced top: leading terms in high degrees stay nonzero upon powering. -/
def ReducedTop (V : ℕ → Submodule k A) (N : ℕ) : Prop :=
  ∀ᶠ d in atTop, ∀ x ∈ V (d + 1), x ^ N ∈ V ((d + 1) * N - 1) → x ∈ V d

end Definitions

/-- Hurwitz lower bound with a good fiber at infinity. -/
def AffineHurwitzBound : Prop :=
  ∀ {k A : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
    {V : ℕ → Submodule k A} {N g : ℕ},
    HasCyclicCotangentSpaces A → DegreeFiltration V N g →
      FiberSizes k A N ∧
      (ReducedTop V N →
        ∃ s : Finset k, 2 * N + 2 * g - 2 ≤ ∑ a ∈ s, (N - (fiber A a).ncard))

end OAI.NumberTheory.ABC.Curve.Hurwitz
