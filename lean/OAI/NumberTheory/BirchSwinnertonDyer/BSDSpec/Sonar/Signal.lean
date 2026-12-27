module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianProjective
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar

open Abelian Filter Set MeasureTheory
open scoped Topology ContDiff

variable {K : Type} [Field K] [NumberField K]

/-- Reciprocal roots of P, with multiplicity. (For P with constant term 1.) -/
def reciprocalRoots (P : Polynomial ℂ) : Multiset ℂ :=
  P.reverse.roots

/-- Sum of jth powers of reciprocal roots. -/
def jet (P : Polynomial ℂ) (j : ℕ) : ℂ :=
  ((reciprocalRoots P).map fun a => a^j).sum

def tones (D : EulerProduct K) (v : FinitePrime K) (j : ℕ) : ℂ :=
  jet (D v) j

/-- Real residues of the logarithmic derivative of the centered L-function.
Requires existence of a meromorphic continuation with at most simple poles. -/
def Marks (D : EulerProduct K) (m : ℂ → ℝ) : Prop :=
  ∃ Q : ℂ → ℂ, Meromorphic Q ∧
    EqOn Q (logDeriv (fun z => D.L (1+z))) {z | 1/2 < z.re} ∧
    ∀ z, Tendsto (fun w => (w-z)*Q w) (𝓝[≠] z) (𝓝 (m z : ℂ))

section

-- Abstract index type (finite primes) and size function
variable {ι : Type} (q : ι → ℕ)

/-- The size of a prime power. Exponent j+1 at (v,j). -/
def size (i : ι × ℕ) : ℕ := q i.1 ^ (i.2+1)

def time (i : ι × ℕ) : ℝ := Real.log (size q i)

def atom (t : ι → ℕ → ℂ) (i : ι × ℕ) : ℂ :=
  -↑(Real.log (q i.1)) * t i.1 (i.2+1) / size q i

def lap (φ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (z*x) * φ x

/-- Distributional identity on the open positive ray, with absolute convergence. -/
def Pulse (t : ι → ℕ → ℂ) (m : ℂ → ℝ) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    HasSum (fun z => m z * lap φ z) (∑ᶠ i, atom q t i * φ (time q i))

end

def Resonant (D : EulerProduct K) : Prop :=
  (∀ r : ℝ, {i : FinitePrime K × ℕ | time q i ≤ r}.Finite) ∧
  (∃! m, Marks D m) ∧
  ∀ m, Marks D m →
    (∀ E : Set ℂ, IsCompact E → (E ∩ Function.support m).Finite) ∧
    Pulse q (tones D) m

def Explicit : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : Points K), A.IsAV →
    (EulerOk A ∧ ∀ D, IsEuler A D → Resonant D) ∧
    ∀ b : A.Coeff, IsIdempotentElem b →
      ProjectionOk A b ∧ ∀ D, IsProj A b D → Resonant D

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar
