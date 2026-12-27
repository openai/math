module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions: an Euler product specified by Frobenius polynomials

See also `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler` for the analytic API.  We store a monic (characteristic)
polynomial, as opposed to its reversal.  Typically `ι` is the set of finite places;
we work generically given norms `q : ι → ℕ` satisfying a summability condition.
Every `L` in this file denotes an actual Euler product; analytic continuations are
separate objects.

**Shift convention:** We use the variable in which the inverse local factor is
`det (1 - q^(-z) F)` if the polynomial is the characteristic polynomial of `F`.
For Artin factors this will usually be `z = s`. For abelian varieties we'll
use geometric Frobenius on *homology*, thus `z = s - 1` and `AV.L A s` uses
`A.euler.L (s - 1)`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Polynomial

/-- One (usually monic) polynomial per place. -/
abbrev Euler (ι : Type*) := ι → Polynomial ℂ

namespace Euler

/-- Structure supplying norms of the places. -/
class Base (ι : Type*) where
  q : ι → ℕ
  one_lt (v : ι) : 1 < q v
  summable {x : ℝ} : 1 < x → Summable (fun v ↦ (q v : ℝ) ^ (-x))
export Base (q)

variable {ι : Type*}

/-- Power sum of eigenvalues at a place (would equal `tr(F^n)`). -/
def tr (E : Euler ι) (v : ι) (n : ℕ) : ℂ :=
  ((E v).roots.map (· ^ n)).sum

/-- Real polynomials. -/
def IsReal (E : Euler ι) : Prop :=
  ∀ v, (E v).map (starRingEnd ℂ) = E v

/-- Omit some local factors (replace by the polynomial `1`). -/
def without (E : Euler ι) (S : Set ι) : Euler ι :=
  have := Classical.decPred (· ∈ S)
  fun v ↦ if v ∈ S then 1 else E v

variable [Base ι]

/-- Inverse local factor at one place. -/
def D (E : Euler ι) (v : ι) (z : ℂ) : ℂ :=
  (E v).reverse.eval ((q v : ℂ) ^ (-z))

/-- Finite product of inverse local factors. -/
def DS (E : Euler ι) (S : Finset ι) (z : ℂ) : ℂ :=
  ∏ v ∈ S, E.D v z

/-- Euler product (not its analytic continuation). -/
def L (E : Euler ι) (z : ℂ) : ℂ :=
  ∏' v, (E.D v z)⁻¹

/-- Uniform local bounds ensuring absolute convergence for `σ + 1 < re z`. -/
structure Good (E : Euler ι) (σ : ℝ) : Prop where
  monic (v : ι) : (E v).Monic
  root_le (v : ι) (x : ℂ) : x ∈ (E v).roots → ‖x‖ ≤ (q v : ℝ) ^ σ
  degree_bdd : ∃ d, ∀ v, (E v).natDegree ≤ d

/-- Term with power exponent `n+1` of the log local factor. -/
def logTerm (E : Euler ι) (v : ι) (n : ℕ) (z : ℂ) : ℂ :=
  E.tr v (n + 1) * ((q v : ℂ) ^ (-z)) ^ (n + 1) / (n + 1)

/-- Log of the local factor (i.e. log of the inverse of `D`). -/
def logLocal (E : Euler ι) (v : ι) (z : ℂ) : ℂ :=
  ∑' n, E.logTerm v n z

/-- Euler logarithm. -/
def logL (E : Euler ι) (z : ℂ) : ℂ :=
  ∑' v, E.logLocal v z

/-- Term with power exponent `n+1` of the *negative* derivative of the log local factor. -/
def negDerivTerm (E : Euler ι) (v : ι) (n : ℕ) (z : ℂ) : ℂ :=
  E.tr v (n + 1) * ((q v : ℂ) ^ (-z)) ^ (n + 1) * Real.log (q v)

instance : Base Nat.Primes where
  q p := p.val
  one_lt p := p.prop.one_lt
  summable hx := by
    exact (Real.summable_nat_rpow.mpr (neg_lt_neg hx)).comp_injective Subtype.val_injective

@[simp] theorem q_natPrime (p : Nat.Primes) : q p = p.val := rfl

end Euler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
