module

public import OAI.ArithmeticGeometry.Langlands.Pack.Corner
public import OAI.ArithmeticGeometry.Langlands.Pack.Sweep
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Scalar arithmetic theorem interface

Here we finish stating the geometric inputs and scalar-arithmetic
conclusions needed in Paper 8.
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands
open Filter

variable {K : Type} [NormedField K]

/-- Local light-prime packing test data for Paper 8.

`u` is suitable for shifting by `n*u` when `n` ranges through an
interval of integers of entropy `kT` nats. `R` are the translating
primes. For each translating prime q there is a phase showing this
prime can read the residue of n mod `ℓ q`. In a wider window the
mass of all primes where the phase isn't invisible is very small,
as is the mass of all the primes using this same letter.
Also included is a far box of comparable entropy. -/
structure LocalTrial (s : Seq K) (base : PhaseBase K)
    (T k ε H S cost : ℝ) (R : Finset Nat.Primes)
    (ℓ : Nat.Primes → Nat.Primes) (u : K) (B : Box K) : Prop where
  shift : ‖u‖ ≤ Real.exp (-10*k*T) ∨ ((∀ n : ℕ, ‖(n : K)‖ ≤ 1) ∧ ‖u‖ ≤ 1)
  slot : R ⊆ band T (T+1/100)
  long : ∀ q ∈ R, ε*T ≤ PNT.primes.L (ℓ q)
  upper : ∀ q ∈ R, PNT.primes.L (ℓ q) ≤ H
  probe : ∀ q ∈ R, ∃ (θ : K) (bad : Finset Nat.Primes),
    ‖θ‖ ≤ Real.exp (Real.exp (10*T)) ∧
    dist (base (θ * (s q 1 * u))) (↑((ℓ q : ℕ) : ℝ)⁻¹ : AddCircle (1 : ℝ)) ≤
      Real.exp (-Real.exp (4*T)) ∧
    mass bad ≤ Real.exp (-ε*T) ∧
    (∀ q' ∈ R, ℓ q' = ℓ q → q' ∈ bad) ∧
    ∀ p ∈ band (T-10) (T+10), p ∉ bad →
      dist (base (θ * (s p 1 * u))) 0 ≤ Real.exp (-Real.exp (4*T))
  scale : k*T ≤ B.m
  valid : B.Valid
  contains : ∀ n : ℕ, (n : ℝ) ≤ Real.exp (2*k*T) → u*n ∈ B.pts
  far : ∀ p ∈ band 0 S, ∀ prec : ℝ, B.Small prec cost (s p 1) B.carrier

/-- Packing bound needed as geometric input. A local trial with a
suitable far box has negligible mass of translating primes.

Here k is the fixed slow scale. -/
def LocalPack (s : Seq K) (base : PhaseBase K) : Prop :=
  ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (ε : ℝ), Huge (U.cls T) → 0 < ε →
    let k i := slow (T i)
    let kT := U.cls (fun i ↦ k i * T i)
    ∀ (H S cost : I → ℝ) (R : I → Finset Nat.Primes)
      (ℓ : I → Nat.Primes → Nat.Primes) (u : I → K) (B : I → Box K),
      U.cls H ≺ₙ kT → U.cls S ≺ₙ kT → Huge (U.cls S) → U.cls T ≺ₙ U.cls S →
      U.cls cost ≺ₙ kT →
      U.cls (fun i ↦ (B i).m) ≼ₙ kT → Limited (U.cls (fun i ↦ (B i).err)) →
      (∀ᶠ i in U.f, LocalTrial s base (T i) (k i) ε (H i) (S i) (cost i)
        (R i) (ℓ i) (u i) (B i)) →
      Negligible (U.cls k) (U.cls (fun i ↦ mass (R i)))

/-- Subexponential denominator bound along powers of a single prime. -/
def TinyDen (s : Seq K) : Prop :=
  ∀ (p : Nat.Primes) (ε : ℝ), 0 < ε →
    ∀ᶠ j : ℕ in atTop, ∃ n : ℕ, 0 < n ∧ n ≤ Real.exp (j * ε) ∧
      IsIntegral ℤ ((n : K) * s p j)

/-- Root integrality corollary for any presentation as power sums. -/
def RootsIntegral (s : Seq K) : Prop :=
  ∀ (p : Nat.Primes) {L : Type} [Field L] (f : K →+* L)
    {ι : Type} [Fintype ι] (α : ι → L),
    (∀ j : ℕ, 0 < j → f (s p j) = ∑ i, α i ^ j) →
    ∀ i, IsIntegral ℤ (α i)

variable [CharZero K]

/-- One finite degree field and bounds on the house.
Field may be enlarged to contain one extra algebraic element.
Sharp estimate uses a log-star bound (compare n-fold iterated exponential),
and we include a slightly weaker bound convenient for downstream work. -/
def House (s : Seq K) : Prop :=
  ∀ z : K, IsAlgebraic ℚ z →
    ∃ (E : IntermediateField ℚ K) (t : Seq E) (C : ℝ),
      FiniteDimensional ℚ E ∧ z ∈ E ∧ 0 < C ∧
      ∀ p j, 0 < j →
        (t p j : K) = s p j ∧
        ∀ σ : E →ₐ[ℚ] ℂ,
          ‖σ (t p j)‖ ≤ Real.exp (C * tau p j ^ (1.01 : ℝ)) ∧
          ∀ n : ℕ, tau p j ≤ Real.exp^[n] 1 →
            ‖σ (t p j)‖ ≤ Real.exp (C^(n+1) * tau p j)

/-- The arithmetic implication needed by Paper 8. -/
def Theorem (K : Type) [NormedField K] [CharZero K] (base : PhaseBase K) : Prop :=
  ∀ s : Seq K, PowerSum s →
    ∀ d : ℤ, Transfer s → Chain (twisted d s) →
      Corner s → LocalPack s base → NoShallow base s → NoDeep True base s →
      House s ∧ RootsIntegral s

/-- Base character for real arithmetic is just taking fractional part. -/
def realBase : PhaseBase ℝ where
  toFun x := x
  map_zero' := by simp
  map_add' := by simp

/-- Real arithmetic implication. -/
def Paper8Arithmetic : Prop := Theorem ℝ realBase

end OAI.ArithmeticGeometry.Langlands.Pack
