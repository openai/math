module
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Analytic.Order

/-!
# Elliptic curve comparator specifications

Mathlib-only formulations in Weierstrass coordinates.
See `Strong` below.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Classical
open Filter

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace BSDSpec.Elliptic

variable (E F : WeierstrassCurve ℚ)

/-- Every rational map E ⇢ F over ℚ is constant. Indeed a rational map
amounts to a point over the function field. Here we ask that every pair of
coordinates is constant, i.e. rational.

Used in the algebraic independence result. Pairwise non-isogenous elliptic
curves satisfy this familiar condition: a nonconstant rational map would
extend to a morphism of smooth projective curves; translating the origin
back to the origin gives an isogeny over ℚ. -/
def NoQMap : Prop :=
  let K := E.toAffine.FunctionField
  let i := algebraMap ℚ K
  ∀ x y : K, (F.baseChange K).toAffine.Equation x y →
    (∃ a : ℚ, i a = x) ∧ (∃ b : ℚ, i b = y)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

/-- The equation is minimal at all finite places (in particular integral). -/
def Minimal : Prop :=
  ∀ p : Nat.Primes, (E.baseChange ℚ_[p]).IsMinimal ℤ_[p]

abbrev MW := E.toAffine.Point
abbrev Points (K : Type) [Field K] [CharZero K] :=
  (E.baseChange K).toAffine.Point

/-! ### Sha -/

abbrev Gamma (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

variable {E} in
def act (K : Type) [Field K] [CharZero K] (σ : Gamma K)
    (x : Points E (AlgebraicClosure K)) : Points E (AlgebraicClosure K) :=
  WeierstrassCurve.Affine.Point.map σ.toAlgHom x

abbrev Cochain := Gamma ℚ → Points E (AlgebraicClosure ℚ)

/-- Restriction is a coboundary. This is written requiring the condition
for any embedding of algebraic closures (the coboundary presenting point
can depend on the embedding). -/
def Split (f : Cochain E) (K : Type) [Field K] [CharZero K] : Prop :=
  ∀ i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K,
    ∃ x : Points E (AlgebraicClosure K),
      ∀ (σ : Gamma K) (τ : Gamma ℚ), (∀ a, σ (i a) = i (τ a)) →
        WeierstrassCurve.Affine.Point.map i (f τ) = act K σ x - x

structure IsSha (f : Cochain E) : Prop where
  continuous : IsLocallyConstant f
  cocycle (σ τ : Gamma ℚ) : f (σ * τ) = f σ + act ℚ σ (f τ)
  real : Split E f ℝ
  padic (p : Nat.Primes) : Split E f ℚ_[p]

/-- Locally trivial continuous cocycles modulo coboundaries. -/
def Sha : Type :=
  Quot (fun f g : {f // IsSha E f} =>
    ∃ x : Points E (AlgebraicClosure ℚ), ∀ σ : Gamma ℚ,
      f.val σ - g.val σ = act ℚ σ x - x)

/-! ### Height for 2[0], regulator -/

def naiveHeight (P : MW E) : ℝ := Height.logHeight P.xRep

/-- Canonical height limit along doubling. -/
def canonicalHeight (P : MW E) : ℝ :=
  limUnder atTop (fun n : ℕ => naiveHeight E ((2^n : ℕ) • P) / 4^n)

def pairing (P Q : MW E) : ℝ :=
  (canonicalHeight E (P + Q) - canonicalHeight E P - canonicalHeight E Q) / 2

abbrev torsion := AddCommGroup.torsion (MW E)

def IsBasis {r : ℕ} (P : Fin r → MW E) : Prop :=
  Function.Bijective (fun c : Fin r → ℤ =>
    ((∑ i, c i • P i : MW E) : MW E ⧸ torsion E))

def regulator {r : ℕ} (P : Fin r → MW E) : ℝ :=
  (Matrix.of fun i j => pairing E (P i) (P j)).det

/-! ### Tamagawa factors -/

variable (p : Nat.Primes)

/-- For a minimal equation: points nonsingular mod p.
A non-integral coordinate means the point reduces to infinity; for integral
coordinates we test the partial derivatives. -/
def nonsingular : Points E ℚ_[p] → Prop
  | .zero => True
  | .some x y _ =>
    let W := E.baseChange ℚ_[p]
    ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖2*y + W.a₁*x + W.a₃‖ = 1 ∨ ‖W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄)‖ = 1

/-- Group of points nonsingular mod p (for a minimal equation). -/
def smoothSubgroup : AddSubgroup (Points E ℚ_[p]) :=
  AddSubgroup.closure {x | nonsingular E p x}

def tamagawa : ℕ := (smoothSubgroup E p).index

/-! ### Real period -/

/-- Plane chart Y ≠ 0. Coordinate -X/Y is a local parameter at infinity. -/
def chart : Points E ℝ → Option (ℝ × ℝ)
  | .zero => some (0, 0)
  | .some x y _ => if y = 0 then none else some (-x/y, 1/y)

/-- The exponential for the given equation. The derivative in -X/Y is
one since d(-X/Y) at infinity agrees there with the invariant differential.
The other chart coordinate should tend to zero (both actually differentiable). -/
def IsExp (f : ℝ →+ Points E ℝ) : Prop :=
  ∃ u v : ℝ → ℝ, HasDerivAt u 1 0 ∧ ContinuousAt v 0 ∧
    ∀ᶠ t in nhds 0, chart E (f t) = some (u t, v t)

/-- Total real period. Via the exponential coordinate, the integral of
the absolute invariant differential on one real component is the positive
generator of the period group. We multiply by the index of the image of
the exponential, to include all components. -/
def IsPeriod (Ω : ℝ) : Prop :=
  ∃ f : ℝ →+ Points E ℝ, IsExp E f ∧
    ∃ T : ℝ, IsLeast {t | 0 < t ∧ f t = 0} T ∧ Ω = T * f.range.index

/-! ### Statement -/

structure Arithmetic : Prop where
  finite_torsion : Finite (torsion E)
  exists_basis : ∃ (r : ℕ) (P : Fin r → MW E), IsBasis E P
  finite_sha : Finite (Sha E)
  hasLimit (x : MW E) :
    Tendsto (fun n : ℕ => naiveHeight E ((2^n : ℕ) • x) / 4^n) atTop
      (nhds (canonicalHeight E x))
  pairing_add_right (x y z : MW E) : pairing E x (y + z) = pairing E x y + pairing E x z
  pairing_diag (x : MW E) : pairing E x x = canonicalHeight E x
  isPeriod : ∃ Ω, IsPeriod E Ω ∧ 0 < Ω
  mem (p : Nat.Primes) (x : Points E ℚ_[p]) :
    x ∈ smoothSubgroup E p ↔ nonsingular E p x
  finite : Set.Finite {p | tamagawa E p ≠ 1}

/-- Leading coefficient formula, with analytic continuation to (at least)
a neighborhood of the closed ray [1,∞) and the region of absolute
convergence. L-series as in Mathlib, on Re s > 3/2. -/
def Formula : Prop :=
  ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s | 3/2 < s.re ∨ (s.im = 0 ∧ 1 ≤ s.re)} ∧
    (∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s) ∧
    ∀ (r : ℕ) (P : Fin r → MW E), IsBasis E P →
      analyticOrderAt L 1 = r ∧
      ∀ Ω, IsPeriod E Ω →
        iteratedDeriv r L 1 / r.factorial =
          (Ω * regulator E P * Nat.card (Sha E) / (Nat.card (torsion E) : ℝ)^2 *
            (∏ᶠ p, tamagawa E p : ℕ) : ℝ)

def Strong : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∀ s : ℂ, 3/2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s) ∧
    (∃ c : WeierstrassCurve.VariableChange ℚ, Minimal (c • E)) ∧
    (∀ (c : WeierstrassCurve.VariableChange ℚ) (s : ℂ), 3/2 < s.re →
      E.LSeries s = (c • E).LSeries s) ∧
    (Minimal E → Arithmetic E ∧ Formula E)

end BSDSpec.Elliptic

end OAI.NumberTheory.BirchSwinnertonDyer
