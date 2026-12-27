module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Completion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import Mathlib.Analysis.Meromorphic.Order


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar

open Abelian Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace Windows

/-! ## Long intervals -/

/-- Limit of a statistic s(a,L) on intervals [a,a+L] as L → ∞, uniformly in a ≥ 1. -/
def Along {E : Type} [MetricSpace E] (s : ℝ → ℝ → E) (c : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ a : ℝ, 1 ≤ a → dist (s a L) c < ε

def avg (x : ℝ → ℝ) (a L : ℝ) : ℝ :=
  (∫ y in a..a+L, x y) / L

/-- Limit of empirical variance (variance = second moment minus squared mean).
For R and W, `Samples` ensures integrability of these moment tests. -/
def LimVariance (x : ℝ → ℝ) (v : ℝ) : Prop :=
  Along (fun a L => avg (fun y => (x y)^2) a L - (avg x a L)^2) v

def wave (t y : ℝ) : ℂ := Complex.exp (t * Complex.I * y)

/-- Long-interval Fourier coefficient at angular frequency t. -/
def Coefficient (x : ℝ → ℝ) (t : ℝ) (c : ℂ) : Prop :=
  Along (fun a L => (∫ y in a..a+L, x y * conj (wave t y)) / (L : ℂ)) c

/-! ## The window statistic -/

variable {K : Type} [Field K] [NumberField K]

def window (A : Points K) (h y : ℝ) : ℝ :=
  ∑ᶠ v : FinitePrime K,
    if Real.exp y < q v ∧ (q v : ℝ) ≤ Real.exp (y+h)
      then Real.log (q v) * Real.log (A.normalized v 1)
      else 0

/-- v(h) is the limiting variance of W for every width h > 0. -/
def WindowVariance (A : Points K) (v : ℝ → ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → LimVariance (window A h) (v h)

/-- Limiting random variable for W. -/
def windowLaw (A : Points K) (m : ℂ → ℝ) (h : ℝ) (ω : Ω) : ℝ :=
  A.rank * h + increment (Z m) h ω

-- All frequencies indexed by t ∈ ℝ, including both signs.
-- Division at zero means the central term is always omitted.
def amplitude (m : ℂ → ℝ) (t : ℝ) : ℂ :=
  (m (t * Complex.I) : ℂ) / (t * Complex.I)

def power (m : ℂ → ℝ) (t : ℝ) : ℝ :=
  (m (t * Complex.I) / t)^2

def covariance (m : ℂ → ℝ) (h : ℝ) : ℝ :=
  ∑' t, power m t * Real.cos (t*h)

def variance (m : ℂ → ℝ) (h : ℝ) : ℝ :=
  2 * (covariance m 0 - covariance m h)

/-- Statistics of R and W. -/
structure Statistics (A : Points K) (m : ℂ → ℝ) : Prop where
  phases : Phases m
  law : Samples (error A) (Z m)
  law_window (h : ℝ) : 0 < h → Samples (window A h) (windowLaw A m h)
  summable : Summable (power m)
  covariance_eq (h : ℝ) :
    (∫ ω, Z m (ω * phase h) * Z m ω ∂μ) = covariance m h
  avg_error : Along (avg (error A)) 0
  avg_window (h : ℝ) : 0 < h → Along (avg (window A h)) (A.rank * h)
  variance_error : LimVariance (error A) (covariance m 0)
  variance_window : WindowVariance A (variance m)
  continuous_variance : Continuous (variance m)
  coeff_variance (t : ℝ) : t ≠ 0 → Coefficient (variance m) t (-2 * (power m t : ℂ))
  coeff_error (t : ℝ) : Coefficient (error A) t (amplitude m t)
  coeff_window (h t : ℝ) :
    0 < h → t ≠ 0 → Coefficient (window A h) t ((wave t h - 1) * amplitude m t)

/-- Joint law: the same phases for any finite list (and shifts). -/
def Joint {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (A : ∀ i, Points (K i)) : Prop :=
  ∀ (m : ι → ℂ → ℝ), (∀ i, Marks (A i).euler (m i)) →
  ∀ (s h : ι → ℝ), (∀ i, 0 ≤ s i) → (∀ i, 0 < h i) →
    Samples
      (fun y i => (error (A i) (y+s i), window (A i) (h i) (y+s i)))
      (fun ω i => (Z (m i) (ω * phase (s i)), windowLaw (A i) (m i) (h i) (ω * phase (s i))))

/-! ## More on fluctuations -/

/-- A window of width ℓ starting at a, now smoothed. -/
def smoothWindow (A : Points K) (φ : ℝ → ℝ) (a ℓ : ℝ) : ℝ :=
  (∑ᶠ v : FinitePrime K,
    if Real.exp a < q v ∧ (q v : ℝ) ≤ Real.exp (a+ℓ)
      then φ ((Real.log (q v) - a) / ℓ) * Real.log (q v) * Real.log (A.normalized v 1)
      else 0) / ℓ

/-- Thus with ℓ chosen sufficiently large, for every sufficiently large a,
the nearest integer is exactly the rank. -/
def SmoothSuccess (A : Points K) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ 0 = 0 → φ 1 = 0 → (∫ t in (0:ℝ)..1, φ t) = 1 →
    ∃ C : ℝ, ∀ a ℓ : ℝ, 1 ≤ a → 1 ≤ ℓ →
      |smoothWindow A φ a ℓ - A.rank| ≤ C * (1/ℓ + 1/a)

/-- Averaging the log product on short intervals. -/
def ShortAverage (A : Points K) : Prop :=
  ∃ C : ℝ, ∀ y h : ℝ, 1 ≤ y → 0 < h → h ≤ 1 →
    IntervalIntegrable (fun t => Real.log (product A t)) volume y (y+h) ∧
    |avg (fun t => Real.log (product A t)) y h - (Real.log (scale A) + A.rank * Real.log y)| ≤
      C * (1 + (Real.log h)^2) / y

/-- Arbitrarily late pairs of nearby cutoffs with opposite excursions. -/
def Excursions (A : Points K) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ Y : ℝ, ∃ a b : ℝ, Y < a ∧ a < b ∧ b < a + δ ∧
    (1-δ) * (gammaDegree A : ℝ) * Real.log (Real.log a) ≤ -error A a ∧
    (1-δ) * (gammaDegree A : ℝ) * Real.log (Real.log b) ≤ error A b

/-! ## Individual cutoffs -/

def Historical (A : Points K) : Prop :=
  Tendsto (ratio A) atTop (𝓝 1)

def normalizedTrace (A : Points K) (x : ℝ) : ℂ :=
  (∑ᶠ v : FinitePrime K, if (q v : ℝ) ≤ x then tones A.euler v 1 else 0) / (x : ℂ)

def bandwidth (y : ℝ) : ℝ :=
  Real.exp (y/2) * y^3

/-- Spectral sum in a rectangle (division at zero means the
central term is always omitted). -/
def rectangle (m : ℂ → ℝ) (y a H : ℝ) : ℂ :=
  ∑ᶠ z : ℂ, if -a ≤ z.re ∧ z.re ≤ 0 ∧ |z.im| ≤ H
    then (m z : ℂ) / z * Complex.exp (z * y)
    else 0

def stripSum (m : ℂ → ℝ) (y : ℝ) : ℂ :=
  rectangle m y (3 * Real.log y / y) (bandwidth y)

/-! ## Collecting -/

open Classical in
/-- Sharper information in the presence of a functional equation.
In particular a sharp cutoff formula using just the critical line,
uniformly in the truncation height H in the indicated range. -/
structure Reflected (A : Points K) (m : ℂ → ℝ) : Prop where
  off_axis (z : ℂ) : z.re ≠ 0 →
    m z = if ∃ n : ℕ, z = -(n+1 : ℂ) then (gammaDegree A : ℝ) else 0
  orders (N : ℝ) (Λ : ℂ → ℂ) : Completion A N Λ → ∀ z : ℂ,
    (z.re = 0 → ∃ k : ℤ, meromorphicOrderAt Λ z = ↑k ∧ m z = k) ∧
    (z.re ≠ 0 → meromorphicOrderAt Λ z = 0)
  excursions : 0 < A.dim → Excursions A
  support :
    0 < A.dim → Full (Z m) ∧ ∀ h : ℝ, 0 < h → Full (windowLaw A m h)
  cutoff :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y in atTop, ∀ H : ℝ, bandwidth y ≤ H →
      ‖(error A y : ℂ) - rectangle m y 0 H‖ < ε
  criterion :
    Historical A ↔
      (fun y => rectangle m y 0 (bandwidth y)) =o[atTop] (fun y : ℝ => y)

/-- Conclusions for one abelian variety.

Includes some facts also in `Sharp` (e.g., the tail). This lets us
see particularly clearly what's being proved in the elliptic case.
See `Windows` itself for more (e.g., an O(1/y) strengthening of the
critical-line cutoff formula). -/
structure Observation (A : Points K) : Prop where
  finite (y : ℝ) : {v : FinitePrime K | (q v : ℝ) ≤ Real.exp y}.Finite
  counts (v : FinitePrime K) : 0 < A.normalized v 1
  scale_pos : 0 < scale A
  tail :
    ∃ c C : ℝ, 0 < c ∧ ∀ Y V : ℝ, 1 ≤ Y → 0 ≤ V →
      volume {y | y ∈ Set.Icc Y (Y+1) ∧ V < |error A y|}
        ≤ .ofReal (C * Real.exp (-c * Real.sqrt V))
  window_eq (h y : ℝ) : 0 < h → 0 < y →
    IntervalIntegrable (fun t => error A t / t) volume y (y+h) ∧
    window A h y = A.rank * h + error A (y+h) - error A y - ∫ t in y..y+h, error A t / t
  window_asymptotic (h : ℝ) :
    0 < h → (fun y => window A h y - (A.rank * h + error A (y+h) - error A y)) =O[atTop]
      (fun y : ℝ => 1 / y)
  smooth : SmoothSuccess A
  short : ShortAverage A
  marks : ∃! m, Marks A.euler m
  spectrum (m : ℂ → ℝ) : Marks A.euler m →
    (∀ E : Set ℂ, IsCompact E → (E ∩ Function.support m).Finite) ∧
    (∀ z : ℂ, m (conj z) = m z) ∧
    (∀ z : ℂ, m z ≠ 0 → z.re ≤ 0) ∧
    m 0 = A.rank
  statistics (m : ℂ → ℝ) : Marks A.euler m → Statistics A m
  unique_completion (N N' : ℝ) (Λ Λ' : ℂ → ℂ) :
    Completion A N Λ → Completion A N' Λ' → N = N' ∧ ∀ z, Λ =ᶠ[𝓝[≠] z] Λ'
  reflected : Reflects A → ∀ m, Marks A.euler m → Reflected A m

structure Elliptic : Prop where
  probability : IsProbabilityMeasure μ
  elliptic (A : Points ℚ) : A.IsAV → A.dim = 1 →
    Observation A ∧
    A.tau = 1 ∧
    (∃ (N : ℕ) (Λ : ℂ → ℂ), Completion A N Λ ∧ Differentiable ℂ Λ) ∧
    (∀ m, Marks A.euler m → ∀ z, 0 ≤ m z)
  elliptic_joint {ι : Type} [Fintype ι] (A : ι → Points ℚ) :
    (∀ i, (A i).IsAV) → (∀ i, (A i).dim = 1) → Joint A
  /-- If two curves give the same limiting variance function of h. -/
  variance_determines (A B : Points ℚ) : A.IsAV → B.IsAV → A.dim = 1 → B.dim = 1 →
    ∀ v, WindowVariance A v → WindowVariance B v → A.Isogenous B

end Windows

open Windows

structure Windows : Prop extends Windows.Elliptic where
  observations {K : Type} [Field K] [NumberField K] (A : Points K) :
    A.IsAV → Observation A
  joint {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      (A : ∀ i, Points (K i)) :
    (∀ i, (A i).IsAV) → Joint A
  trace {K : Type} [Field K] [NumberField K] (A : Points K) : A.IsAV →
    ((fun y => Real.log (ratio A y) + normalizedTrace A (Real.exp y)) =O[atTop]
      (fun y : ℝ => 1 / y)) ∧
    (Historical A ↔ Tendsto (normalizedTrace A) atTop (𝓝 0))
  strip {K : Type} [Field K] [NumberField K] (A : Points K) :
    A.IsAV → ∀ m, Marks A.euler m →
      ((fun y => (error A y : ℂ) - stripSum m y) =O[atTop] (fun y : ℝ => 1 / y)) ∧
      (Historical A ↔ stripSum m =o[atTop] (fun y : ℝ => y))
  reflected_strip {K : Type} [Field K] [NumberField K] (A : Points K) :
    A.IsAV → Reflects A → ∀ m, Marks A.euler m →
      ∃ C : ℝ, ∀ᶠ y in atTop, ∀ H : ℝ, bandwidth y ≤ H →
        ‖(error A y : ℂ) - rectangle m y 0 H‖ ≤ C / y
  res_L {K : Type} [Field K] [NumberField K] (A : Points K) :
    A.IsAV → ∀ s : ℂ, 3/2 < s.re → (A.res ℚ).euler.L s = A.euler.L s
  res_marks {K : Type} [Field K] [NumberField K] (A : Points K) :
    A.IsAV → ∀ m, (Marks A.euler m ↔ Marks (A.res ℚ).euler m)
  /-- If the signed measurements (nonconstant Fourier coefficients of W)
  agree, within the class with functional equation. -/
  signed {K : Type} [Field K] [NumberField K] (A : Points K)
      {L : Type} [Field L] [NumberField L] (B : Points L) :
    A.IsAV → B.IsAV → Reflects A → Reflects B →
    (∀ h t : ℝ, 0 < h → t ≠ 0 →
      ∃ c, Coefficient (window A h) t c ∧ Coefficient (window B h) t c) →
    (A.res ℚ).Isogenous (B.res ℚ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar
