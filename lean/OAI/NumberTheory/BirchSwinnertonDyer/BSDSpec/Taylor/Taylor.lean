module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Analytic.OfScalars


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Elliptic Filter

/-- Data specifying both the entire function L and the completion. -/
structure Page where
  N : ℕ
  ε : ℤ
  r : ℕ
  H : ℂ → ℂ

namespace Page

variable (P : Page)

def A : ℝ := Real.sqrt P.N / (2 * Real.pi)

def u (z : ℂ) := (P.A : ℂ) ^ (-z) * (Complex.Gamma (1 + z))⁻¹ * P.H z

def L (s : ℂ) := (s - 1) ^ P.r * P.u (s - 1)

def G (z : ℂ) := z ^ P.r * P.H z

/-- Real leading coefficient. -/
def B := (P.u 0).re

/-- Taylor coefficient. -/
def tc (f : ℂ → ℂ) (j : ℕ) := iteratedDeriv j f 0 / j.factorial

def c := tc (fun z => Complex.log (P.u z))

end Page

variable (E F : WeierstrassCurve ℚ)

/-- L-series, continuation, functional equation. Characterizes the page. -/
structure Records (P : Page) : Prop where
  elliptic : E.IsElliptic
  positive : 0 < P.N
  entire : Differentiable ℂ P.H
  central : P.H 0 ≠ 0
  reflection (z : ℂ) : P.G (-z) = P.ε * P.G z
  matchesL (s : ℂ) : 3/2 < s.re → P.L s = E.LSeries s

def Pages : Set Page := {P | ∃ X : WeierstrassCurve ℚ, Records X P}

namespace Page
variable (P : Page)

def m (t : ℝ) := analyticOrderNatAt P.G (Complex.I * t)
def heights : Set ℝ := {t | 0 < t ∧ P.m t ≠ 0}
def first := sInf P.heights

def radius (f : ℂ → ℂ) := (FormalMultilinearSeries.ofScalars ℂ (tc f)).radius

/-- Tail of the zeta series, used with n ≥ 2. -/
def tail (a n : ℕ) : ℝ := ∑' k : ℕ, 1 / ((a : ℝ) + k + 1) ^ n

/-- Positive half of the ordinate axis. -/
abbrev Half := Set.Ioi (0 : ℝ)

structure Series : Prop where
  real : P.u 0 = (P.B : ℂ)
  leading_pos : 0 < P.B
  H_zero : P.H 0 = (P.B : ℂ)
  entire : Differentiable ℂ P.L
  rank : analyticOrderAt P.L 1 = P.r
  rootNumber : P.ε = (-1) ^ P.r
  leading : iteratedDeriv P.r P.L 1 / P.r.factorial = P.B
  following :
    iteratedDeriv (P.r+1) P.L 1 / (P.r+1).factorial =
      (Real.eulerMascheroniConstant - Real.log P.A) * P.B
  multiplicity (t : ℝ) : analyticOrderAt P.G (Complex.I * t) = P.m t
  line (z : ℂ) : P.G z = 0 → z.re = 0
  infinite : P.heights.Infinite
  least : IsLeast P.heights P.first
  summable : Summable (fun t : Half => P.m t / (t : ℝ)^2)
  product (z : ℂ) :
    HasProd (fun t : Half => (1 + z^2 / ((t : ℝ) : ℂ)^2) ^ P.m t) (P.H z / P.B)
  positive (n : ℕ) : ∃ b : ℝ, 0 < b ∧ tc P.H (2*n) = b
  radius_inv : radius (fun z => (P.u z)⁻¹) = ENNReal.ofReal (min 1 P.first)
  radius_log : radius (fun z => Complex.log (P.u z)) = ENNReal.ofReal (min 1 P.first)
  odd (n : ℕ) : 0 < n →
    P.c (2*n+1) = (tail 0 (2*n+1) / (2*n+1) : ℝ)
  even (n : ℕ) : 0 < n →
    ∃ S : ℝ, HasSum (fun t : Half => P.m t / (t : ℝ)^(2*n)) S ∧
      P.c (2*n) = (-tail 0 (2*n) / (2*n) + (-1)^(n-1)*S/n : ℝ)
  upper : P.B < 4*P.A^2 / (2^P.r * Real.exp 1)
  upper_additive : 4 ∣ P.N → P.B < P.A

/-- Separation heights, including how T and d are specified among all pages. -/
def cutsOff (T : ℝ) : Prop :=
  0 < T ∧ ∀ Q ∈ Pages,
    (∀ t ∈ Set.Ioc 0 T, P.m t = Q.m t) → P = Q

def jumpsAt (T : ℝ) : Set ℝ :=
  {d | ∃ Q ∈ Pages, (∀ t ∈ Set.Ioo 0 T, P.m t = Q.m t) ∧
    P.m T ≠ Q.m T ∧ d = |(P.m T : ℝ) - Q.m T|}

def gaps (n : ℕ) : Set ℝ :=
  {b | ∃ Q ∈ Pages, P ≠ Q ∧ b = ‖P.c (2*n) - Q.c (2*n)‖}

def Separation : Prop :=
  ∃ T d : ℝ, IsLeast {t | P.cutsOff t} T ∧ IsLeast (P.jumpsAt T) d ∧
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∃ b : ℝ, 0 < b ∧ IsLeast (P.gaps n) b ∧ |n*T^(2*n)*b - d| ≤ θ^n


variable (a : ℕ)

/-- Inner expansion before making the square-root substitution. -/
def linear (z : ℂ) := Complex.log (P.G (a-a*z))

def radical (z : ℂ) := Complex.log (P.G (a*((1-z) ^ ((1:ℂ)/2))))

def h (j : ℕ) := (tc (P.linear a) j).re
def g (j : ℕ) := (tc (P.radical a) j).re

def v (j : ℕ) := -(j : ℝ)*P.g a j - P.r/2

def T (n : ℕ) := P.g a 0 - P.r * Real.log a - ∑ j ∈ Finset.Icc 1 n, P.v a j / j

def weight (t : ℝ) : ℝ := (a : ℝ)^2 / ((a : ℝ)^2 + t^2)

structure Moments : Prop where
  base : ∃ b : ℝ, 0 < b ∧ P.G a = b
  real_h (j : ℕ) : tc (P.linear a) j = P.h a j
  real_g (j : ℕ) : tc (P.radical a) j = P.g a j
  triangle (n : ℕ) :
    let X : Polynomial ℝ := Polynomial.X
    P.h a n =
      ∑ j ∈ Finset.range (n+1), P.g a j * ((2*X-X^2)^j).coeff n
  weights (n : ℕ) : 0 < n →
    HasSum (fun t : Half => P.m t * weight a t ^ n) (P.v a n)
  decay : ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ n, 0 < n →
    0 < P.v a n ∧ P.v a (n+1) ≤ θ * P.v a n
  below (n : ℕ) : Real.log P.B ≤ P.T a n
  error (n : ℕ) (ρ : ℝ) : 0 < n → ρ ∈ Set.Ico (0 : ℝ) 1 → P.v a n ≤ ρ^n →
    P.T a n - Real.log P.B ≤ P.v a n/(n+1) * (ρ/(1-ρ))

/-! ## Explicit count estimates for the inner expansion -/

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

def count (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℕ :=
  Nat.card (W.baseChange (ZMod p)).toAffine.Point

def traceFromCount (p : Nat.Primes) (n : ℕ) : ℤ :=
  (p.val : ℤ) + (if p.val ∣ P.N then 0 else 1) - n

def det (p : Nat.Primes) : ℤ := if p.val ∣ P.N then 0 else p.val

def powerSum (t d : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | k+2 => t*powerSum t d (k+1) - d*powerSum t d k

def arch (j : ℕ) : ℝ :=
  if j = 0 then a*Real.log P.A + Real.log a.factorial
  else if j = 1 then
    -(a : ℝ) * (Real.log P.A + harmonic a - Real.eulerMascheroniConstant)
  else (a : ℝ)^j/j * tail a j

/-- Estimate from prime powers through X, t = prime traces. -/
def estimate (t : Nat.Primes → ℤ) (j X : ℕ) : ℝ :=
  P.arch a j +
    ∑ p ∈ (Finset.range (X+1)).subtype Nat.Prime,
      ∑ k ∈ (Finset.Icc 1 X).filter (fun k => p.val ^ k ≤ X),
        let q := (p.val : ℝ) ^ k
        powerSum (t p) (P.det p) k * (a * Real.log q)^j /
          (k * q^(a+1) * j.factorial)

/-- Explicit value of the count-tail integral. -/
def error (j X : ℕ) : ℝ :=
  let b := (a : ℝ) - 1/2
  2 * Real.sqrt X / (X : ℝ)^a * ((a : ℝ)^j / b^(j+1)) *
    ∑ i ∈ Finset.range (j+1), (b * Real.log X)^i / i.factorial

def Bounds (t : Nat.Primes → ℤ) : Prop :=
  ∀ a j X : ℕ, 0 < a → 0 < X → j ≤ ((a : ℝ)+1/2) * Real.log X →
    |P.h a j - P.estimate a t j X| ≤ error a j X

/-- The three-moment row (a = 3) without any point counts. -/
structure Row : Prop where
  rank : P.r ≤ 2
  moment : -6 * P.g 3 3 < 2.7
  rate : P.r = 2 → P.v 3 3 < 0.71^3
  lower : P.r = 2 → P.N = 389 → 0.537 < P.B
  upper : P.r = 2 → P.B < 1.240

end Page

def Independent {d : ℕ} (x : Fin d → MW E) : Prop :=
  ∀ c : Fin d → ℤ, ∑ i, c i • x i = 0 → c = 0

def Test {d : ℕ} (x : Fin d → MW E) (ℓ : Nat.Primes) : Prop :=
  (∀ y : MW E, ℓ.val • y = 0 → y = 0) ∧
  ∀ c : Fin d → Fin ℓ.val, ∀ y : MW E,
    ∑ i, (c i).val • x i = ℓ.val • y → ∀ i, (c i).val = 0

structure ArithmeticData (P : Page) : Prop where
  basis : ∃ x : Fin P.r → MW E, IsBasis E x ∧ Independent E x
  formula : Minimal E → ∀ x : Fin P.r → MW E, IsBasis E x →
    ∀ Ω, IsPeriod E Ω →
      P.B = Ω * regulator E x * Nat.card (Sha E) / (Nat.card (torsion E) : ℝ)^2 *
        (∏ᶠ p, tamagawa E p : ℕ)
  sufficient {d : ℕ} (x : Fin d → MW E) (ℓ : Nat.Primes) :
    Test E x ℓ → Independent E x
  necessary {d : ℕ} (x : Fin d → MW E) :
    Independent E x → d ≤ P.r ∧ ∀ᶠ ℓ in cofinite, Test E x ℓ
  bounds : Minimal E → ∀ W : WeierstrassCurve ℤ, W.baseChange ℚ = E →
    P.Bounds (fun p => P.traceFromCount p (Page.count W p))
  additive : (E.baseChange ℚ_[2]).HasAdditiveReduction ℤ_[2] → 4 ∣ P.N

/-- Twist after completing the square. -/
def twist (d : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, d*(E.a₂+E.a₁^2/4), 0, d^2*(E.a₄+E.a₁*E.a₃/2), d^3*(E.a₆+E.a₃^2/4)⟩

def Prescribed (P : Page) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → P.N ∣ M → ∀ j : ℕ, j ≤ 1 →
    Set.Infinite {d : ℤ |
      Squarefree d.natAbs ∧ 1 < d.natAbs ∧ (M : ℤ) ∣ d-1 ∧
      d.sign = (-1)^j * P.ε ∧
      ∃ Q, Records (twist E d) Q ∧ Q.r = j ∧ Q.N = P.N*d.natAbs^2}

structure Result : Prop where
  records (E : WeierstrassCurve ℚ) : E.IsElliptic → ∃! P, Records E P
  arithmetic (E P) : Records E P → ArithmeticData E P
  same_page (E F P Q) : Records E P → Records F Q → (P = Q ↔ ¬ NoQMap E F)
  taylor : ∀ P ∈ Pages, P.Series
  separation : ∀ P ∈ Pages, P.Separation
  finite (n : ℕ) (C : ℝ) : 0 < n → Set.Finite {P ∈ Pages | ‖P.c (2*n)‖ ≤ C}
  moments : ∀ P ∈ Pages, ∀ a : ℕ, 0 < a → P.Moments a
  row : ∀ P ∈ Pages, P.N ≤ 389 → P.Row
  prescribed (E P) : Records E P → Prescribed E P

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
