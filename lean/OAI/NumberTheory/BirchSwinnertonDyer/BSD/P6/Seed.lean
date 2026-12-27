module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CoeffDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Gaussian

/-!
# The coefficient objects used in the positive sample argument

Shared vocabulary. We shift from base objects Tate = ℤ(1), elliptic
H₁, and Gaussian sign twist of Tate, i.e., the exponent `n` counts the twists
**after** this base object. Thus the lines have total twist n+1.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open Common P4

/-- Tate, elliptic or Gaussian. -/
inductive SampleSeed where
  | tate
  | ell (E : EC ℚ)
  | rose

namespace SampleSeed

/-- Base system (in the line cases already contains a twist). -/
@[instance_reducible]
def coeff : SampleSeed → Coeff
  | .tate => Coeff.tate
  | .ell E => E.cof
  | .rose => Coeff.tate.gauss

/-- Range of integer samples. -/
def major : SampleSeed → ℕ → Prop
  | .tate, n => 1 ≤ n
  | .ell _, n => 2 ≤ n
  | .rose, n => 1 ≤ n

/-- Determinant weight, exponent in normalization. -/
def w : SampleSeed → ℕ → ℕ
  | .tate, n => n + 1
  | .ell _, n => 2*n + 1
  | .rose, n => n + 1

class NotRose (Y : SampleSeed) : Prop where
  out : Y ≠ rose

instance : NotRose tate := ⟨by simp⟩
instance (E : EC ℚ) : NotRose (ell E) := ⟨by simp⟩

/-- Base group, for Euler product data. -/
def gs (Y : SampleSeed) [h : Y.NotRose] : GS ℚ := by
  cases Y with
  | tate => exact .Gm ℚ
  | ell E => exact E.toGS
  | rose => exact (h.out rfl).elim

/-- A set of primes containing all bad places (possibly empty).
At omitted primes the Euler polynomial has full degree. -/
def Supports : SampleSeed → Finset Nat.Primes → Prop
  | .tate, _ => True
  | .ell E, S => ∀ q ∉ S, E.degree q = 2
  | .rose, S => ∀ q ∉ S, q.val ≠ 2

/-- Base Euler data (no extra shift). -/
def euler : SampleSeed → Euler Nat.Primes
  | .tate => fun p => tate.gs.euler (ratPlace p)
  | .ell E => fun p => (ell E).gs.euler (ratPlace p)
  | .rose => Interpolation.gaussian

open Polynomial in
def eulerQ : SampleSeed → Nat.Primes → Polynomial ℚ
  | .tate => tate.gs.eulerQ
  | .ell E => (ell E).gs.eulerQ
  | .rose => fun p => if p.val = 2 then 1 else X - C ((ZMod.χ₄ p.val : ℚ) / p.val)

variable (Y : SampleSeed)

/-- Coefficient at a sample point. -/
abbrev obj (n : ℕ) : Coeff := Y.coeff.shift n

/-- Rational inverse local factor at any integer shift. -/
def pFactor (p : Nat.Primes) (n : ℤ) : ℚ :=
  (Y.eulerQ p).reverse.eval ((p : ℚ) ^ (-n))

/-- Rational inverse local factor at the sample point. -/
def δ (n : ℕ) (p : Nat.Primes) : ℚ := Y.pFactor p n

section
variable [h : Y.NotRose]

lemma euler_eq : Y.euler = fun p => Y.gs.euler (ratPlace p) := by
  cases Y
  · rfl
  · rfl
  · exact (h.out rfl).elim

lemma eulerQ_eq : Y.eulerQ = Y.gs.eulerQ := by
  cases Y
  · rfl
  · rfl
  · exact (h.out rfl).elim

lemma pFactor_eq : Y.pFactor = Y.gs.pFactor := by
  funext p n
  rw [pFactor,eulerQ_eq]
  rfl

end

lemma Supports.mono {Y} {S S' : Finset Nat.Primes}
    (h : Supports Y S) (h' : S ⊆ S') : Supports Y S' := by
  cases Y
  · trivial
  · exact fun p hp => h p (fun e => hp (h' e))
  · exact fun p hp => h p (fun e => hp (h' e))

end SampleSeed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
