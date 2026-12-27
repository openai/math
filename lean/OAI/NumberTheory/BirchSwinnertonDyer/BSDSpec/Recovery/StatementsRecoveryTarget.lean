module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5.P5
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
open Abelian P5
open scoped Polynomial

/-- Complexification. -/
def toC (P : ℤ[X]) : ℂ[X] :=
  P.map (Int.castRingHom ℂ)

def eulerProduct (P : ℕ → ℤ[X]) : EulerProduct ℚ :=
  fun v => toC (P (q v))

structure Target where
  A : Points ℚ
  av : A.IsAV
  X : Arithmetic A
  P : ℕ → ℤ[X]
  outside (p : ℕ) : ¬ p.Prime → P p = 1
  euler : IsEuler A (eulerProduct P)
  v : ℂ → ℝ
  m : ℂ → ℝ
  Q : ℂ → ℂ
  spectrum : Spectrum (centered (eulerProduct P)) A.rank X.B v m Q

def eigen (P : ℤ[X]) : Multiset ℂ :=
  (toC P).reverse.roots

def powers (P : ℤ[X]) (j : ℕ) : ℂ :=
  ((eigen P).map (· ^ j)).sum

namespace Target

variable (T : Target)

abbrev D : EulerProduct ℚ := eulerProduct T.P

/-- Dimension (size of a basis of the Lie algebra). -/
abbrev g : ℕ := T.X.d

abbrev poles : Set ℂ := P5.poles T.Q

/-- Trace, for the j-th power; see `Founded.trace`. -/
def t (p j : ℕ) : ℤ :=
  round (powers (T.P p) j).re

/-- Normalized count coordinate: `P p` evaluated at `1/p`. -/
def scale (p : ℕ) : ℚ :=
  (T.P p).eval₂ (Int.castRingHom ℚ) (p : ℚ)⁻¹

/-- Raw count coordinate: normalized times `p ^ g`. -/
def raw (p : ℕ) : ℚ :=
  (p : ℚ) ^ T.g * T.scale p

/-- N contains all primes of reduced Euler degree. -/
def Bound (N : ℕ) : Prop :=
  0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → (T.P p).natDegree = 2*T.g

end Target

/-- Availability for every AV; intrinsic data. -/
structure Founded : Prop where
  targets (A : Points ℚ) : A.IsAV → ∃ T : Target, T.A = A
  unique (T U : Target) : T.A.Isogenous U.A →
    T.g = U.g ∧ T.A.rank = U.A.rank ∧ T.X.B = U.X.B ∧ T.P = U.P ∧
    T.poles = U.poles ∧ T.m = U.m ∧ Set.EqOn T.Q U.Q T.polesᶜ ∧ T.v = U.v
  bound (T : Target) : ∃ N, T.Bound N
  degree (T : Target) (p) : (T.P p).natDegree ≤ 2*T.g
  constant (T : Target) (p) : (T.P p).coeff 0 = 1
  trace (T : Target) (p j) : (T.t p j : ℂ) = powers (T.P p) j
  weil (T : Target) (p) (z) : z ∈ eigen (T.P p) → ‖z‖ ≤ Real.sqrt p

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
