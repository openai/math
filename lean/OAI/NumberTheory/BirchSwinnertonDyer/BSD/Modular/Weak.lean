module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs

/-!
# Weak modularity data

Here the Euler factors to match exclude a finite set of places, and
we use a form depleted at those same places. We don't assert newness
or any details on the level other than existence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common
open scoped UpperHalfPlane

open Polynomial in
/-- Local Euler match at a spherical prime. Euler datum here is the
characteristic polynomial (not reversed), geometric Frobenius,
homology; hence roots of modulus 1/√q at good q. -/
def MatchFactor (E : EC ℚ) (q : Nat.Primes) (t : ℤ) : Prop :=
  E.euler (ratPlace q) = X^2 - C (t / (q.val : ℂ)) * X + C ((q.val : ℂ)⁻¹)

/-- Coefficients of the Euler product with a finite set of primes
deleted (and quadratic Euler factors at all other primes). -/
structure Series (E : EC ℚ) (S : Finset Nat.Primes) (a : ℕ → ℤ) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  delete (q) (h : q ∈ S) (n) : a (q.val * n) = 0
  hecke (q) (h : q ∉ S) (n) :
    a (q.val * n) = a q * a n - (if q.val ∣ n then q.val * a (n / q.val) else 0)
  factor (q) (h : q ∉ S) : MatchFactor E q (a q)

/-- The series gives a weight-two modular cusp form for Γ₀ of some level. -/
def ModularSeries (a : ℕ → ℤ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ f, IsCuspForm (CongruenceSubgroup.Gamma0 N) 2 f ∧
    QSeries 1 f (fun n => a n)

/-- Weak modularity of an elliptic curve. -/
def Weak (E : EC ℚ) : Prop :=
  ∃ S a, Series E S a ∧ ModularSeries a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
