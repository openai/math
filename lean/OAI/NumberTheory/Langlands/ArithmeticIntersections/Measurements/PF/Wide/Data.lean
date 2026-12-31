module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Budget
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Data for sensor comparison

Generality for the full comparison theorem. This extends the version
for downstream applications (`PF.Receiver`, `Budget`).

* `Model`: geometry of a sensor group. `A`: aperture. `exposure`: exposure.
  `Live`: permits marking some clauses as padding.
* `Permits`: tariffs and their associated disk enlargement & leakage charge.
  Uses an equivalent-for-applications, sometimes smaller, rate.
* `Gauges`: polynomial gauges.
* `Disk`: disk enlargement & leakage charge per sensor, log-radius & disk
  excess per embedding, gauge system. Disk excess can be any upper bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open MeasureTheory Meters
open scoped RealInnerProductSpace ENNReal

variable {I J W : Type}

/-- Geometry of a group, centered at the origin.

* Group members: finite `I`.
* Clauses: finite nonempty `J`. For padding (including from zero clauses),
  add clauses at the head site with strictly greater intercept; thus even
  unequal numbers of clauses per sensor are allowed.
* The *pieces* of each clause are indexed by the same finite nonempty `W`
  used for the records, for convenience. Can pad records or pieces by
  repetition.
-/
structure Model (I J W : Type) where
  w : W → Plane
  point : Plane
  h : I → ℝ
  side : I → J → W → Plane × ℝ

namespace Model

variable (m : Model I J W)

def g (q : Plane) : ℝ := ⨆ j, ⟪m.w j, q⟫

def head (i : I) (q : Plane) : ℝ := ⟪m.point, q⟫ + m.h i

def clause (i : I) (j : J) (q : Plane) : ℝ :=
  ⨆ k, (⟪(m.side i j k).1, q⟫ + (m.side i j k).2)

def f (i : I) (q : Plane) : ℝ := min (m.head i q) (⨅ j, m.clause i j q)

def exposure (i : I) : ℝ := (Λ Plane).real {q | m.g q ≤ m.f i q}

def A (i : I) : ℝ := (Λ Plane).real {q | m.g q ≤ m.head i q}

structure Valid : Prop where
  zero_mem : 0 ∈ Set.range m.w
  h_neg : ∀ i, m.h i < 0
  excess_lt : ∀ i, ∫⁻ q, ENNReal.ofReal (m.f i q - m.g q) ∂Λ Plane < ⊤

/-- Clauses not used for padding (per group member). -/
def Live (active : I → Finset J) : Prop :=
  ∀ i j, j ∉ active i → ∀ q, m.head i q < m.clause i j q

/-- Signed clause tariff. The null axis can use either sign. -/
def rates (t : Bool → J → ℝ) (j : J) (q : Plane) :=
  t (if q.im < 0 then false else true) j

/-- Where tariff `j` might have to be paid. -/
def zone (i : I) (t : Bool → J → ℝ) (j : J) : Set Plane :=
  {q | m.g q ≤ m.head i q ∧ m.clause i j q ≤ m.head i q ∧
    ∀ k, m.clause i k q < m.g q → rates t j q ≤ rates t k q}

/-- Leakage rate (ink). On head contact, this gives:

* if any clause is strictly below `g`, the cheapest such tariff;
* else, the most expensive tariff among clauses not above the head
  (zero if none). Can bound this case by the most expensive live tariff.
-/
def ink (i : I) (t : Bool → J → ℝ) (q : Plane) :=
  ⨆ j, (m.zone i t j).indicator (rates t j) q

def leakage (i : I) (t : Bool → J → ℝ) := ∫ q, m.ink i t q ∂Λ Plane

def factor (active : Finset J) (t : Bool → J → ℝ) : ℝ :=
  max 1 (∑ s, ∑ j ∈ active, Real.exp (-t s j))

/-- Valid disk enlargement `L` and leakage charge `G`. Theorem:
may use `L = factor` for nonnegative tariffs on live clauses,
`G = leakage` (padding clauses never pay/see no effect). -/
def Permits [Fintype J] (i : I) (L G : ℝ) : Prop :=
  1 ≤ L ∧ ∀ ε : ℝ, 0 < ε → ∃ t : Bool → J → ℝ, (∀ s j, 0 < t s j) ∧
    (∑ s, ∑ j, Real.exp (-t s j)) < L ∧ m.leakage i t ≤ G + ε

end Model

variable {X K : Type} [Field K]

structure Gauges (I K : Type) [CommSemiring K] where
  Q : I → MvPolynomial I K
  n : I → ℕ

namespace Gauges

variable (g : Gauges I K)

def topTerm (i : I) : I →₀ ℕ := Finsupp.single i (g.n i)

/-- Correction indices. -/
def Lower (i : I) (z : I →₀ ℕ) : Prop :=
  z ≠ g.topTerm i ∧ (g.Q i).coeff z ≠ 0

variable [Fintype I]

def diff (h : I → ℝ) (i : I) (z : I →₀ ℕ) : ℝ :=
  (∑ j, z j * h j) - g.n i * h i

structure Valid (m : Model I J W)
    (E : Finset Nat.Primes) (γ : Nat.Primes → ℝ) : Prop where
  pos : ∀ i, 0 < g.n i
  top : ∀ i, (g.Q i).coeff (g.topTerm i) = 1
  triangular (i z) : g.Lower i z → 0 < g.diff m.h i z
  small : ∀ (p : Nat.Primes), p ∉ E ∨ γ p = 0 → ∀ (σ : K →+* QpBar p) (i z),
    ‖σ ((g.Q i).coeff z)‖ ≤ 1
  strict : ∀ p ∈ E, 0 < γ p → ∀ (σ : K →+* QpBar p) (i z), g.Lower i z →
    ‖σ ((g.Q i).coeff z)‖ < Real.exp (γ p * g.diff m.h i z)

end Gauges

structure Disk (I X K : Type) [Field K] extends Gauges I K where
  /-- Enlargement factor. -/
  L : I → ℝ
  /-- Leakage charge. -/
  G : I → ℝ
  /-- Log-radius. -/
  D : I → (K →+* ℂ) → ℝ
  /-- Disk log excess bound. -/
  Y : I → (K →+* ℂ) → X → ℝ

namespace Disk

variable (o : Disk I X K)

def radius (σ : K →+* ℂ) (i : I) : ℝ := o.L i * Real.exp (o.D i σ)

structure Valid [Fintype I] [Fintype J] (m : Model I J W) (y : I → X → K)
    (E : Finset Nat.Primes) (γ : Nat.Primes → ℝ) : Prop where
  gauges : o.toGauges.Valid m E γ
  permits : ∀ i, m.Permits i (o.L i) (o.G i)
  bound : ∀ (σ : K →+* ℂ) x (v : I → ℂ), (∀ i, ‖v i - σ (y i x)‖ ≤ o.radius σ i) →
    ∀ i, ‖MvPolynomial.eval v ((o.Q i).map σ)‖ ≤
      Real.exp (o.n i * (o.D i σ + o.Y i σ x))

end Disk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
