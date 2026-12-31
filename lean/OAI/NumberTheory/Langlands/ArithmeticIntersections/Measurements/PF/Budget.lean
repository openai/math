module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Receiver
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Sensor syntax: budget

Offer for an arithmetic comparison. Support scale `a`, at each measured prime
`p ∈ E` scale `γ p`. Values and polynomial gauges over one finite Galois
extension per group. Every letter- and embedding-dependent cost accounted
for by polydisk data.

The comparison will have secant form (no existential subgradient). At support
the profiles move by `-δ * d`, and letter scores move by `-δ * levy`. We compare
with `δ * fee` at this moving configuration. Thus `d = 0` can charge positive
log-radii on full exposure, or `d` equal to the (possibly negative) average
log-radius avoids exposure cost by moving the profile (e.g. on markers).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open Meters (favg)

variable {I J L K : Type} [Field K]

structure Gauge.Valid (g : Gauge I K) (r : Receiver I J)
    (E : Finset Nat.Primes) (γ : Nat.Primes → ℝ) : Prop where
  monic : ∀ i, (g.P i).Monic
  integral : ∀ i n, IsIntegral ℤ ((g.P i).coeff n)
  degree : ∀ i, 0 < g.n i
  tilt : ∀ i, g.c i ≠ 0 → r.h i < r.h r.root
  small : ∀ p : Nat.Primes, (p ∉ E ∨ γ p = 0) →
    ∀ (σ : K →+* QpBar p) (i), ‖σ (g.c i)‖ ≤ 1
  root_margin : ∀ p ∈ E, 0 < γ p → ∀ (σ : K →+* QpBar p) (i),
    ‖σ (g.c i)‖ < Real.exp (γ p * (r.h r.root - r.h i))

theorem Gauge.Valid.root {g : Gauge I K} {r : Receiver I J} {E γ}
    (h : g.Valid r E γ) : g.c r.root = 0 := by
  by_contra hn
  exact (h.tilt _ hn).false

/-- Fee proposal for a receiver. -/
structure Offer (I J L K : Type) [Field K] where
  gauge : Gauge I K
  tariff : I → Tariff J
  /-- Profile descent. -/
  d : I → ℝ
  /-- Head exposure bound. -/
  A : I → ℝ
  /-- Log-radius. -/
  D : I → (K →+* ℂ) → ℝ
  /-- Log-excess bound on the disk. -/
  H : I → (K →+* ℂ) → L → ℝ
  /-- Exponential-cost intercept. -/
  b : I → (K →+* ℂ) → L → ℝ

namespace Offer

variable (o : Offer I J L K) (r : Receiver I J)

def radius (i : I) (σ : K →+* ℂ) : ℝ := (o.tariff i).factor * Real.exp (o.D i σ)

def levy (l : L) : ℝ :=
  ∑ᶠ i, o.A i * favg (fun σ => o.b i σ l)

def feeAt (i : I) : ℝ :=
  (o.tariff i).charge r i +
    o.A i * favg (fun σ => Psi.charge (o.H i σ) (o.b i σ)) +
    r.exposure i * (favg (o.D i) - o.d i)⁺

def fee : ℝ := ∑ᶠ i, o.feeAt r i

structure Valid (o : Offer I J L K) (r : Receiver I J) (y : I → L → K)
    (E : Finset Nat.Primes) (γ : Nat.Primes → ℝ) : Prop where
  gauge : o.gauge.Valid r E γ
  tariff : ∀ i, (o.tariff i).Valid r i
  aperture : ∀ i, r.aperture i ≤ o.A i
  H_nonneg : ∀ i σ l, 0 ≤ o.H i σ l
  b_nonneg : ∀ i σ l, 0 ≤ o.b i σ l
  disk : ∀ (σ : K →+* ℂ) l (z : I → ℂ), (∀ i, ‖z i - σ (y i l)‖ ≤ o.radius i σ) →
    ∀ i, ‖(o.gauge.map σ).eval r.root i z‖ ≤
      Real.exp (o.gauge.n i * (o.D i σ + o.H i σ l))

end Offer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
