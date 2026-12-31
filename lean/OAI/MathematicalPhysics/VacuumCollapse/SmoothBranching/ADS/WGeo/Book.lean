module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Slots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The primary design

Part of the reflecting proof. Interface for choosing the geometry of
the primary membranes, as in ADS §H “Radial acceleration and the control
of nonradial rays” and §H stability.

* `Pattern`: the classical layout (`T`, `R`, `m`).
* `Plan`: adds the width choices used to tune the slope at the equator.
* `Book`: an atlas of plans; each achieves the backward blue-shift bound
  with its own tolerance. Also includes a horizontal stability test.
* `book`: the chosen plan throughout the station construction and after
  diagonalization.
* `breath`: conversion to slow time.

All here in ordinary real numbers. Mass unscaled, i.e. in the units of
the design with first mass about one; only when actually using the design
do we scale by a common factor, making the total mass small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra
open scoped Real

/-- The radial energy-rate target. -/
def target : ℝ := 509 / 1000

/-! Pair potential, its rate and derivatives. Time difference `t`,
sum `r` of signed radii. Used off (0,0). -/
namespace Pair

def F (t r : ℝ) : ℝ :=
  -(Real.log (t ^ 2 + r ^ 2)) / 2 + t ^ 2 / (t ^ 2 + r ^ 2)

/-- Minus the t-derivative of F. -/
def f (t r : ℝ) : ℝ :=
  t * (t ^ 2 - r ^ 2) / (t ^ 2 + r ^ 2) ^ 2

def fT (t r : ℝ) : ℝ :=
  (6 * t ^ 2 * r ^ 2 - t ^ 4 - r ^ 4) / (t ^ 2 + r ^ 2) ^ 3

/-- `F_U` in ADS. -/
def dR (t r : ℝ) : ℝ :=
  -r * (3 * t ^ 2 + r ^ 2) / (t ^ 2 + r ^ 2) ^ 2

end Pair

structure Pattern (n : ℕ) where
  T : Fin n → ℝ
  R : Fin n → ℝ
  m : Fin n → ℝ

namespace Pattern

/-- The number of chambers. -/
abbrev n {k : ℕ} (_ : Pattern k) := k

variable {n : ℕ} (p : Pattern n)

def total : ℝ := ∑ i, p.m i

def level : ℝ := ∑ j, p.m j * Pair.F (-p.T j) (p.R j)

/-- Force matrix. -/
def pull (i j : Fin n) : ℝ :=
  Pair.f (p.T i - p.T j) (p.R i + p.R j)

def Force : Prop := ∀ i, ∑ j, p.m j * p.pull i j = 0

def dilation (i : Fin n) : ℝ :=
  ∑ j, p.m j * Pair.dR (p.T i - p.T j) (p.R i + p.R j)

/-- `C_i` of the lock equation. -/
def lock (i : Fin n) : ℝ :=
  p.level - (∑ j, p.m j * Pair.F (p.T i - p.T j) (p.R i + p.R j)) +
    p.R i * p.dilation i

/-- Limiting majority sideband speed W. -/
def wind (i : Fin n) : ℝ :=
  p.dilation i - p.lock i / (2 * p.R i)

/-- Coefficient of `-|z|` in the common optical cusp. -/
def jump : ℝ :=
  ∑ i, p.m i * (p.R i ^ 2 / (p.T i ^ 2 + p.R i ^ 2))

def pole : ℝ := ∑ i, p.m i * (-p.T i / (p.T i ^ 2 + p.R i ^ 2))

def equator : ℝ := ∑ i, p.m i * Pair.f (-p.T i) (p.R i)

/-- Coefficient `a_i` of the contribution to the belt velocity. -/
def kick (i : Fin n) : ℝ :=
  2 * p.m i * (-p.T i) ^ 3 / (p.T i ^ 2 + p.R i ^ 2) ^ 2

def tau (i j : Fin n) : ℝ :=
  (p.T i ^ 2 + p.R i ^ 2 - (p.T j ^ 2 + p.R j ^ 2)) / (2 * (p.T i - p.T j))

def cross (i : Fin n) : ℝ :=
  (p.T i ^ 2 + p.R i ^ 2) / (2 * p.T i)

def shift (s : ℝ) : Pattern n :=
  { p with T := fun i => p.T i + s }

/-- Classical shape conditions, besides blue-shift and horizontal tests. -/
structure Shape : Prop where
  many : 7 ≤ n
  R_pos (i) : 0 < p.R i
  m_pos (i) : 0 < p.m i
  T_ne (i) : p.T i ≠ 0
  T_inj : Function.Injective p.T
  R_inj : Function.Injective p.R
  single : ∃! i, 0 < p.T i
  minority : Function.Injective fun i => p.m i / p.R i
  force : p.Force
  rank (i j) : i ≠ j → 0 < Pair.fT (p.T i - p.T j) (p.R i + p.R j)
  lock_pos (i) : 0 < p.lock i
  equator : 516 / 1000 < p.equator
  pole : p.equator < p.pole

def factor [Request] [Design] : ℝ := Wave.p₀ / p.total

end Pattern

/-- Predicate for achieving the horizontal stability margin, supplied
by the stability analysis. -/
class Horizontal where
  ok : {n : ℕ} → Pattern n → Prop

/-- Predicate for achieving the classical backward blue-shift margin,
supplied by the meridian-weight construction. Argument k controls requested
precision. -/
class Blue where
  ok : ℕ → {n : ℕ} → Pattern n → Prop

/-- Add width choices.

`g` is the Gaussian squeeze (universal parameter from binding). We use
a very softly diverging narrow-to-broad frequency ratio, so the majority
state becomes exactly Gaussian in the limit.

`ip` is inverse coherent width: in primary units the majority rescaled
frequency is to be ip²/R. The minority rescaled frequency is to be
r²·`fm`, with r the soft small parameter. -/
structure Plan (n : ℕ) extends Pattern n where
  g : ℝ
  ip : Fin n → ℝ
  fm : Fin n → ℝ

/-- Auxiliary field of the vertical nondegeneracy tests. -/
class AlgebraBase where
  base {n : ℕ} (g : ℝ) (p : Pattern n) : Subfield ℝ
  countable {n : ℕ} (g : ℝ) (p : Pattern n) : Countable (base g p)

namespace Plan

variable {n : ℕ} (p : Plan n)

def shift (s : ℝ) : Plan n :=
  { p with toPattern := p.toPattern.shift s }

def fp (i : Fin n) : ℝ := p.ip i ^ 2 / p.R i

/-- Squared width (twice variance) of the limiting Gaussian vertical
disruption, before dividing by ip². -/
def V (i : Fin n) (t : ℝ) : ℝ :=
  p.R i ^ 2 * p.g + (t - p.T i) ^ 2 / p.g

/-- Squared width converted to belt coordinates Y, before dividing
by ip². This formula extends `V(cross) / cross²` across zero time. -/
def C (i : Fin n) : ℝ :=
  ((2 * p.T i) ^ 2 * p.R i ^ 2 * p.g + (p.R i ^ 2 - p.T i ^ 2) ^ 2 / p.g) /
    (p.T i ^ 2 + p.R i ^ 2) ^ 2

/-- Width of the erf velocity transition. -/
def width (i : Fin n) : ℝ := √(p.C i) / p.ip i

/-- Equatorial slope up to a positive factor. -/
def slope : ℝ := ∑ i, p.kick i / p.width i

/-- To express algebraic independence for the echo tests, delete one
majority frequency. -/
abbrev Tags (i : Fin n) :=
  (Fin n ⊕ Fin n) ⊕ ({j : Fin n // j ≠ i} ⊕ Fin n)

def freqs (i : Fin n) : Tags i → ℝ :=
  Sum.elim (Sum.elim p.T p.R) (Sum.elim (fun j => p.fp j.1) p.fm)

/-- Shape and genericity properties. The three further tests have
their own providers. -/
structure Good : Prop extends Pattern.Shape p.toPattern where
  g_pos : 0 < p.g
  ip_pos (i : Fin n) : 0 < p.ip i
  fm_pos (i : Fin n) : 0 < p.fm i
  wind_ne (i) : p.wind i ≠ 0
  wind_inj : Function.Injective p.wind
  separate (i j) : i ≠ j →
    p.V i (p.tau i j) * p.C j ≠ p.V j (p.tau i j) / p.g
  width_pos (i) : 0 < p.width i
  width_inj : Function.Injective p.width
  width_min (i j) : 0 < p.T i → i ≠ j → p.width i < p.width j
  cancel : p.slope = 0
  simple : ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun s => (p.shift s).slope) b 0
  generic (i : Fin n) : AlgebraicIndependent ℤ (p.freqs i)

def Widths [AlgebraBase] : Prop := ∀ i : Fin n,
  AlgebraicIndependent (AlgebraBase.base p.g p.toPattern)
    (fun j : {j : Fin n // j ≠ i} => p.ip j.1)

end Plan

/-- The catalogue, one plan per precision. -/
class Book where
  n (k : ℕ) : ℕ
  plan (k : ℕ) : Plan (n k)
  good (k : ℕ) : (plan k).Good

class BookHorizontal [Book] [Horizontal] : Prop where
  ok (k : ℕ) : Horizontal.ok (Book.plan k).toPattern

class BookBlue [Book] [Blue] : Prop where
  ok (k : ℕ) : Blue.ok k (Book.plan k).toPattern

class BookWidths [Book] [AlgebraBase] : Prop where
  ok (k : ℕ) : (Book.plan k).Widths

instance [Book] (k : ℕ) : NeZero (Book.n k) :=
  ⟨(lt_of_lt_of_le (by decide) (Book.good k).many).ne'⟩

section

variable [Request] [Design] [Book]

/-- Our current plan. -/
abbrev book : Plan (Book.n (c 9)) := Book.plan (c 9)

abbrev Chamber := Fin book.n

theorem book_good : book.Good := Book.good _

end

/-! ## Design assembly

`Refiner` lets us inject slope and genericity properties during
construction of a plan, provided an algebraic rank condition holds.
`Factory` carries out the overall construction, including backward
frequency control in the limiting design. -/

def Pattern.Pivots {n : ℕ} (p : Pattern n) (i k : Fin n) : Prop :=
  ∀ x : Fin n → ℝ, x i = 0 → x k = 0 →
    (∀ l, ∑ j, x j * p.pull l j = 0) → ∀ l, x l = 0

class Refiner [AlgebraBase] : Prop where
  refine (g : ℝ) (hg : 0 < g) (hs : g ≠ 1) {n : ℕ}
      (p : Pattern n) (ho : Odd n)
      (hr : ∀ i, 0 < p.R i) (hm : ∀ i, 0 < p.m i)
      (hf : p.Force) (i j : Fin n) (hne : i ≠ j)
      (hij : p.Pivots i j)
      (ε : ℝ) (he : 0 < ε) :
    ∃ q : Plan n, q.g = g ∧ q.Force ∧
      (∀ k, |q.T k - p.T k| ≤ ε ∧ |q.R k - p.R k| ≤ ε ∧ |q.m k - p.m k| ≤ ε) ∧
      (q.Shape → q.Good ∧ q.Widths)

class Factory [Horizontal] [Blue] [AlgebraBase] : Prop where
  build (g : ℝ) (hg : 0 < g) (hs : g ≠ 1) (k : ℕ) :
    ∃ n : ℕ, ∃ p : Plan n, p.g = g ∧ p.Good ∧ p.Widths ∧
      Horizontal.ok p.toPattern ∧ Blue.ok k p.toPattern

/-! ## Pace interface

`GaugeUp` supplies the primary cell width (= unit of length of the
primary chart). Thus the target rate per unit cylinder time is `pulse`.
-/

section Pace

variable [Request] [Design]

class GaugeUp [Scene] where
  u : Hy ℝ

@[instance_reducible] def GaugeUp.diag [Blocks] [Diag] [∀ [Track], GaugeUp] : GaugeUp where
  u := takeDiag GaugeUp.u

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.GaugeUp.diag

def breath [Book] [Moment] (u : ℝ) : ℝ :=
  book.factor * target * M / (π * u)

variable [Scene] [GaugeUp]

def pulse [Book] [UIdx] : ℝ := breath GaugeUp.u

class GaugeUp.OK : Prop where
  bounds : Ev (d ^ (1.01 * Wave.Bb) ≤ GaugeUp.u ∧ GaugeUp.u ≤ d ^ (0.99 * Wave.Bb))

end Pace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
