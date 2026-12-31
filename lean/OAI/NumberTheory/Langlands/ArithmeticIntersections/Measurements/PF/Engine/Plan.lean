module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Model.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI

/-!
# Plan for funding a quote

Paper I measurements:P. Proof of the technical heart of sensor comparison.
Start here.

A plan is the data for one run at a small secant step `δ`. See `Valid`
for parameters, estimates and smallness conditions.
See `stage` for the mask construction, moving linearly:
* positive scale factor stretches all sites and intercepts, also span;
* a vertical offset translates the whole profile (intercepts, not sites)
  and all oscillator grades for each sensor;
* a leakage direction lowers the strips according to the tariffs and
  boosts the cut oscillators.

Cost-wise we pay for
* a drift discrepancy between the quote's profile descent and the
  archimedean-mean log radius used in the mask;
* the convex penalty (in addition to the levy itself), asymptotically
  exponential-average;
* leakage: additional mask normalization at the leaking end.

The parameters here are fixed before taking truncation limits and running
the common-coefficients construction of `Vertical.Mask`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

open Meters Wide _root_.MeasureTheory

structure Job (I J W L : Type) (K : GField) where
  m : Model I J W
  y : I → L → K
  o : Quote I L K
  r : Account
  γ : Nat.Primes → ℝ
  t : ℝ

variable {I J W L : Type} {K : GField}

structure Job.OK [Fintype I] [Fintype J] (j : Job I J W L K) : Prop where
  model : j.m.Valid
  integral : ∀ i l, IsIntegral ℤ (j.y i l)
  quoteOK : j.o.Valid j.m j.y j.r.E j.γ
  t_pos : 0 < j.t
  γ_nonneg : ∀ q ∈ j.r.E, 0 ≤ j.γ q
  total : ∑ q ∈ j.r.E, j.γ q = j.r.rate * j.t

structure Plan (I J W L : Type) (K : GField) extends Job I J W L K where
  /-- Error allowance at each of several steps, per sensor. -/
  e : ℝ
  /-- Tariffs. -/
  T : I → Bool → J → ℝ
  /-- Tariff on cut, and excess allowance on the cut power end. -/
  C : ℝ
  /-- Excess bound. -/
  H : ℝ
  /-- Aperture slack. -/
  κ : ℝ
  /-- Contact collar. -/
  η : I → ℝ
  /-- Reserve fraction. -/
  σ₀ : ℝ
  δ : ℝ

structure Band where
  near : ℝ
  far : ℝ
  pos : 0 < near
  lt : near < far

namespace Plan
variable (p : Plan I J W L K)

def w := p.δ * p.r.rate
/-- Leakage step. -/
def ρ := p.δ / (1 - p.w)
def θ (i : I) := favg (p.o.D i)

/-- Reserve scale. -/
def b (i : I) := p.t * (p.σ₀ * -p.m.h i)

/-- Center reserve. -/
def v (i : I) := -2 * p.b i
/-- Record reserve. -/
def u (i : I) := -3 * p.b i

/-- Base strip grade: more negative for cheaper strips. -/
def pad (i : I) (s : Bool) (j : J) :=
  p.σ₀ * p.m.h i * Real.exp (-(p.T i s j))

/-- Mask configuration with knobs `a` (scale), `v` (offset) and
`d` (leak). -/
def stage (B : Band) (a : ℝ) (v : I → ℝ) (d : ℝ) : Mask.Config I J W where
  near := B.near
  far := B.far
  reach := a
  w j := a • p.m.w j
  point := a • p.m.point
  h i := a * p.m.h i + v i
  cut i := a * p.m.h i + v i
  bonus _ := d * p.C
  side i s j k := (a • (p.m.side i j k).1, a * (p.m.side i j k).2 + v i - d * p.T i s j)
  d i s j := a * p.pad i s j + v i - d * p.T i s j

def shift (i : I) := -p.δ * p.θ i
def head (i : I) := p.t * p.m.h i + p.shift i

def mid (B : Band) := p.stage B p.t p.shift 0
def left (B : Band) := p.stage B p.t 0 p.ρ
def base (B : Band) (a : ℝ) := p.stage B a 0 0

def tape : Mask.Tape I L K where
  y := p.y
  gauge := p.o.Q
  degree := p.o.n

def ticket [Fintype I] (l : L) := -p.δ * p.o.levy l

/-- Head power rate per step index on the special request. -/
def rate (k : ℕ) (i : I) := (Mask.step k : ℝ) * p.o.n i

/-- Archimedean convex penalty curve. -/
def curve (σ : K →+* ℂ) (i : I) :=
  Psi.env (p.o.Y i σ) (fun l => p.o.A i * p.o.b i σ l)

/-- Actual penalties. -/
def penalty (k : ℕ) (i : I) (j : ℕ) :=
  p.δ * favg (fun σ => p.curve σ i (p.rate k i * j))

def drift (i : I) :=
  p.δ * (p.m.exposure i * (p.θ i - p.o.d i)⁺ + p.e)

def charge (i : I) :=
  p.δ * (p.o.A i * favg (fun σ => Psi.charge (p.o.Y i σ) (p.o.b i σ)) + p.e)

def leak (i : I) :=
  p.ρ * (p.o.G i + 3 * p.e)

def cost [Fintype I] := (∑ i, p.drift i) + ((∑ i, p.charge i) + (1 - p.w) * ∑ i, p.leak i)

variable [Fintype I] [Fintype J]

/-- First, parameters chosen without reference to the secant step. -/
structure Ready : Prop extends p.toJob.OK where
  e_pos : 0 < p.e
  T_pos : ∀ i s j, 0 < p.T i s j
  C_nonneg : 0 ≤ p.C
  disk : ∀ i, 2 * Real.exp (-p.C) +
      (∑ s, ∑ j, Real.exp (-p.T i s j)) ≤ p.o.L i
  power (σ : K →+* ℂ) (i l) :
    Real.exp (p.o.D i σ) + ‖σ (p.y i l)‖ ≤ Real.exp (p.o.D i σ + p.C)
  H_nonneg : 0 ≤ p.H
  excess : ∀ i σ l, p.o.Y i σ l ≤ p.H
  κ_pos : 0 < p.κ
  buffer : (2 * p.κ) * p.H ≤ p.e
  η_pos : ∀ i, 0 < p.η i
  gap : ∀ i, p.m.h i + p.η i < 0
  aperture : ∀ i, (Λ Plane).real (p.m.aperture i (p.η i)) ≤ p.o.A i + p.κ
  contact : ∀ i, (Λ Plane).real (p.m.contact i (p.η i)) * (p.θ i - p.o.d i)⁺ ≤
    p.m.exposure i * (p.θ i - p.o.d i)⁺ + p.e
  wash : ∀ i, (∫ q, p.m.wash i (p.T i) (p.η i) q ∂Λ Plane) ≤ p.o.G i + 2 * p.e
  reserve : 0 < p.σ₀
  collar : ∀ i, 6 * p.b i ≤ p.t * p.η i

structure Valid : Prop extends p.Ready where
  δ_pos : 0 < p.δ
  w_lt : p.w < 1
  offset : ∀ i, -p.δ * p.o.d i ≤ p.b i
  small : ∀ i, -p.b i < p.shift i ∧ p.shift i ≤ p.b i
  pad_shift : ∀ i s j, p.t * p.pad i s j + p.shift i < 0
  leak_lt : ∀ i s j, p.ρ * p.T i s j < p.b i
  priority : ∀ i s j k, p.T i s j < p.T i s k →
    p.t * p.pad i s j - p.ρ * p.T i s j < p.t * p.pad i s k - p.ρ * p.T i s k
  weight : ∀ i z, p.o.Lower i z → 0 < p.o.diff p.head i z


namespace Ready

variable {p} (hp : p.Ready)
include hp

lemma head_neg (i) : p.m.h i < 0 := hp.model.h_neg i

lemma b_pos (i) : 0 < p.b i :=
  mul_pos hp.t_pos (mul_pos hp.reserve (neg_pos.mpr (hp.head_neg i)))

lemma near (i) : p.t * p.m.h i < -6 * p.b i := by
  have := mul_neg_of_pos_of_neg hp.t_pos (hp.gap i)
  linarith [hp.collar i]

lemma pad_neg (i s j) : p.pad i s j < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp.reserve (hp.head_neg i)) (Real.exp_pos _)

lemma pad_priority (i s j k) (h : p.T i s j < p.T i s k) :
    p.pad i s j < p.pad i s k :=
  mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (neg_lt_neg h))
    (mul_neg_of_pos_of_neg hp.reserve (hp.head_neg i))

lemma pad_bound (i s j) : -p.b i ≤ p.t * p.pad i s j := by
  rw [b, mul_neg, mul_neg, neg_neg]
  refine mul_le_mul_of_nonneg_left ?_ hp.t_pos.le
  unfold pad
  conv_lhs => rw [← mul_one (p.σ₀ * _)]
  exact mul_le_mul_of_nonpos_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hp.T_pos ..).le))
    (mul_neg_of_pos_of_neg hp.reserve (hp.head_neg i)).le

lemma head_pad (i s j) : p.m.h i < p.pad i s j :=
  lt_of_mul_lt_mul_left (by linarith [hp.pad_bound i s j, hp.near i, hp.b_pos i]) hp.t_pos.le

lemma A_nonneg (i) : 0 ≤ p.o.A i :=
  measureReal_nonneg.trans (hp.quoteOK.aperture i)

end Ready

namespace Valid

variable {p} (hp : p.Valid)
include hp

lemma w_pos : 0 < p.w := mul_pos hp.δ_pos p.r.rate_pos

lemma ρ_pos : 0 < p.ρ := div_pos hp.δ_pos (by linarith [hp.w_lt])

lemma mul_ρ : (1 - p.w) * p.ρ = p.δ :=
  mul_div_cancel₀ _ (by linarith [hp.w_lt])

lemma cost_eq : p.cost = p.δ * (p.o.fee p.m + Fintype.card I * (5 * p.e)) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, Quote.fee,
    ← Finset.sum_add_distrib, Finset.mul_sum, cost,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [leak, ← mul_assoc, hp.mul_ρ]
  unfold Quote.feeAt drift charge θ
  ring

lemma leak_shift_pos (i s j) : 0 < p.ρ * p.T i s j :=
  mul_pos hp.ρ_pos (hp.T_pos ..)

end Valid
end Plan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
