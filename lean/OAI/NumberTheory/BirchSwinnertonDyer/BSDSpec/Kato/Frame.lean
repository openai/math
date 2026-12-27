module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Tower
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Framing an elliptic curve

Data in common across the cyclotomic tower.
The frame supplies the same periods, Galois representation,
pairing, Kummer maps, analytic continuation and Euler factors
on every branch.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)
open Filter
open scoped Matrix ComplexConjugate PowerSeries.WithPiTopology Classical

/-! ### Betti and Tate coordinates -/
variable (E : WeierstrassCurve ℚ)

abbrev Points (K : Type) [Field K] [CharZero K] :=
  (E.baseChange K).toAffine.Point

variable {E}

/-- Apply a field map to a point. -/
def mapPoint {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) (x : Points E K) : Points E L :=
  WeierstrassCurve.Affine.Point.map f.toRatAlgHom x

/-- The chart coordinates −X/Y, Z/Y (or none if off the chart). -/
def chart {K : Type} [Field K] [CharZero K] : Points E K → Option (K × K)
  | .zero => some (0, 0)
  | .some x y _ => if y = 0 then none else some (-x/y, 1/y)

/-- Exponential in Lie coordinate for the local parameter −X/Y. -/
def IsExp (speed : ℚ) (f : ℂ →+ Points E ℂ) : Prop :=
  Function.Surjective f ∧
  ∀ a : ℂ, ∃ u v : ℝ → ℂ, HasDerivAt u (speed * a) 0 ∧ HasDerivAt v 0 0 ∧
    ∀ᶠ t in nhds (0 : ℝ), chart (f (t • a)) = some (u t, v t)

def κ (p : Primes) (g : Γ) : ℤ_[p]ˣ :=
  cyclotomicCharacter _ p g.toRingEquiv

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Qbar := AlgebraicClosure ℚ
abbrev Closure (p : Primes) := AlgebraicClosure ℚ_[p]

/-- Betti coordinates and corresponding Tate coordinates. `period`
identifies the integral lattice with the kernel of the exponential.
`torsion v n` is the exp of the period for v mod pⁿ divided by pⁿ. -/
structure Betti (E : WeierstrassCurve ℚ) (p : Primes) (P : Places)
    (ι : Type) [Fintype ι] [DecidableEq ι] where
  two : Fintype.card ι = 2
  J : Matrix ι ι ℤ
  alternating : Jᵀ = -J
  unimodular : IsUnit J.det
  exp : ℂ →+ Points E ℂ
  speed : ℚ
  speed_ne : speed ≠ 0
  isExp : IsExp speed exp
  period : (ι → ℤ) →+ ℂ
  injective : Function.Injective period
  lattice (w : ℂ) : w ∈ period.range ↔ exp w = 0
  torsion : (ι → ℤ_[p]) → ℕ → Points E Qbar
  formula (v n) : ∃ y : ι → ℤ, (∀ i, PadicInt.toZModPow n (v i) = y i) ∧
    mapPoint P.ιInf (torsion v n) = exp (period y / p.val ^ n)
  ρ : Γ →* Matrix ι ι ℤ_[p]
  continuous (i j : ι) : Continuous (fun g => ρ g i j)
  action (g v n) : mapPoint g.toAlgHom.toRingHom (torsion v n) = torsion (ρ g *ᵥ v) n
  pairing (g) :
    let j := J.map (Int.castRingHom ℤ_[p])
    (ρ g)ᵀ * j * ρ g = (κ p g).val • j

variable (W : WeierstrassCurve ℤ)

/-- Global minimal Weierstrass hypothesis (ellipticity is stated separately). -/
def IsMinimal : Prop :=
  ∀ q : Primes, ((W.baseChange ℚ).baseChange ℚ_[q]).IsMinimal ℤ_[q]

open Polynomial in
/-- Usual Euler polynomial from reduction (minimal equation). -/
def euler (q : Primes) : Polynomial ℤ :=
  let U := W.baseChange (ZMod q)
  let N : ℤ := Nat.card U.toAffine.Point
  if U.Δ ≠ 0 then
    1 - C (q.val + 1 - N) * X + C (q.val : ℤ) * X^2
  else
    1 - C (q.val - N) * X

def Support (p : Primes) (S : Finset Primes) : Prop :=
  p ∈ S ∧ ∀ q : Primes, q ∉ S → (W.baseChange (ZMod q)).Δ ≠ 0

/-- Value of a character at q. Only used for q ≠ p. -/
def atPrime {R : Type} [Zero R] (f : ℤ_[p]ˣ → R) (q : Primes) : R :=
  if h : IsUnit (q.val : ℤ_[p]) then f h.unit else 0

/-- Euler factors inserted, away from p. -/
def correction {R : Type} [CommRing R] (η : ℤ_[p]ˣ → R) (S : Finset Primes) : R :=
  ∏ q ∈ S.erase p, Polynomial.aeval
    (Ring.inverse (q.val : R) * atPrime η q) (euler W q)

/-- Twist L-function omitting p. -/
def Continues {n : ℕ} (χ : Deck p n →* ℂ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ ∀ s : ℂ, 3/2 < s.re →
    F s ≠ 0 ∧
    HasProd (fun q => if q = p then 1 else
      (Polynomial.aeval (atPrime (χ ∘ reduce p n) q / (q.val : ℂ)^s) (euler W q))⁻¹) (F s)

/-- Coordinates and normalizations in common to the tower:
* Betti/Tate and pairing (`Betti`)
* one Kummer cocycle v via a point of nonzero log s in same Lie coordinate
* Betti vectors y,X of sign e,−e, pairing to 2, y primitive (for each sign e)
* L-values via analytic continuation
-/
structure Frame (W : WeierstrassCurve ℤ) (p : Primes) (P : Places)
    (ι : Type) [Fintype ι] [DecidableEq ι] extends Betti (W.baseChange ℚ) p P ι where
  ζ : ℕ → Closure p
  positive (n) : ∃ x, P.ιInf x = Complex.exp (2 * Real.pi * Complex.I / (p.val : ℂ)^n) ∧
    ζ n = P.ι p x
  sample : Points (W.baseChange ℚ) ℚ_[p]
  s : ℚ_[p]
  nonzero : s ≠ 0
  limit : ∃ m : ℕ, 0 < m ∧ ∃ u w : ℕ → ℚ_[p],
    Tendsto (fun n => u n / p.val^n) atTop (nhds (m * (speed * s))) ∧
    Tendsto (fun n => w n / p.val^n) atTop (nhds 0) ∧
    ∀ᶠ n in atTop, chart (p.val^n • m • sample) = some (u n, w n)
  v : Galois ℚ_[p] → ι → ℤ_[p]
  division : ∃ d : ℕ → Points (W.baseChange ℚ) (Closure p),
    d 0 = mapPoint (algebraMap ℚ_[p] _) sample ∧
    ∀ n, p.val • d (n+1) = d n ∧
      ∀ g : Galois ℚ_[p], mapPoint g.toAlgHom.toRingHom (d n) - d n =
        mapPoint (P.ι p) (torsion (v g) n)
  y : ℤ → ι → ℤ
  X : ℤ → ι → ℤ
  signs (e) : e = 1 ∨ e = -1 →
    conj (period (y e)) = e * period (y e) ∧
    conj (period (X e)) = -e * period (X e) ∧
    y e ⬝ᵥ (J *ᵥ X e) = 2 ∧ ∃ w, w ⬝ᵥ y e = 1
  L (n) (χ : Deck p n →* ℂ) : ℂ
  value (n χ) : ∃ F, Continues W χ F ∧ L n χ = F 1

variable {W}

def Frame.pair {P : Places} (F : Frame W p P ι) (a b : ι → ℤ) : ℤ :=
  a ⬝ᵥ (F.J *ᵥ b)

/-- Character of a cyclotomic branch; k specifies torsion action. -/
structure Branch (p : Primes) (k : ℕ) (η : ℤ_[p]ˣ →* Λ p) : Prop where
  continuous : Continuous η
  torsion (a) : IsOfFinOrder a → η a = PowerSeries.C (a.val ^ k)
  variable_eq : ∃ γ, γ.val = (if p.val = 2 then 5 else 1 + (p.val : ℤ_[p])) ∧
    η γ = 1 + PowerSeries.X

/-- Global minimal models exist. -/
def HasModels : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ (c : WeierstrassCurve.VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = c • E ∧ (W.baseChange ℚ).IsElliptic ∧ IsMinimal W

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
