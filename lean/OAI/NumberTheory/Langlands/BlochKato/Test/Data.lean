module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Input to the numerical argument and the layout of markers

We interface via a certificate calculus. The numerical side of the proof
will produce a certificate from little more than some prime-averaged spectral facts; the energy
side will give a contradiction from such a certificate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Test

open Filter
open scoped Topology

/-- Numerical inputs. See `Good` below. -/
structure Input (P : Type) where
  w : ℝ
  /-- rank to detect -/
  rank : ℝ
  /-- denominator for mask probability -/
  J : ℝ
  /-- length of axis prime -/
  len : P → ℝ
  /-- E1 Frobenius weight -/
  d : P → ℝ
  /-- Projection test availability: can attain translation error ≤ first argument with
  relative projection rank (phase-averaged at prime) equal to second argument -/
  projects : P → ℝ → ℝ → Prop
  /-- uncontrolled constant for thermal cap, coercivity threshold and catalyst errors -/
  C : ℝ
  /-- loss factor in matching squared weights uniformly on a bin of given width -/
  stretch : ℝ → ℝ
  /-- uncontrolled constant for spectral error at given width and taper fraction -/
  kernel : ℝ → ℝ → ℝ

namespace Input

variable {P : Type} (i : Input P)

def LocallyFinite : Prop := ∀ u, {p | i.len p ≤ u}.Finite

/-- PNT for weighted primes. -/
def Mean (h : i.LocallyFinite) (r : P → ℝ) (m : ℝ) : Prop :=
  Tendsto (fun u : ℝ =>
    Real.exp (-u) * (∑ p ∈ (h u).toFinset, i.len p * r p)) atTop (𝓝 (m / i.J))

structure ZeroWeight (h : i.LocallyFinite) : Prop where
  d_range (p : P) : i.d p ∈ Set.Icc 0 4
  all_mean : i.Mean h (fun _ => 1) 1
  d_mean : i.Mean h i.d 2
  near : ∃ b > 0, ∀ η > 0, ∃ (r : P → ℝ) (C : ℝ),
    (∀ p, r p ∈ Set.Icc 0 C) ∧ i.Mean h r 1 ∧
    ∀ p, 0 < r p → ∃ β ∈ Set.Icc b 1, i.projects p η β

structure Good : Prop where
  w_nneg : 0 ≤ i.w
  two_lt : 2 < i.rank
  J_pos : 0 < i.J
  len_bound (p : P) : 1/10 < i.len p
  locallyFinite : i.LocallyFinite
  unbounded (u : ℝ) : ∃ p, u ≤ i.len p
  zeroWeight : i.w = 0 → i.ZeroWeight locallyFinite
  c_ge : 1 ≤ i.C
  stretch_ge (x : ℝ) : 1 ≤ i.stretch x
  stretch_lim : Tendsto i.stretch (𝓝[>] 0) (𝓝 1)
  kernel_ge (x y : ℝ) : 1 ≤ i.kernel x y

end Input

/-- Low=negative pitch, high=positive pitch. Also tags axes: low/vertical,
high/horizontal, measuring thickness/age. -/
inductive Side
  | low
  | high
deriving DecidableEq

def Side.swap : Side → Side
| .low => .high
| .high => .low

/-- Parameters at an axis node, or at a single pitch on a band. -/
structure Temp where
  /-- base depth, in thermal units -/
  τ : ℝ
  /-- squared weight -/
  W : ℝ

def Temp.Good (T : Temp) : Prop := T.τ ∈ Set.Ioc 0 2 ∧ 0 < T.W

/-- Band. Plateau prescription as function of bin's left endpoint. Bins have width `1/N`
in scaled pitch magnitude; `lo`, `hi` multiples thereof. -/
structure Band where
  side : Side
  lo : ℝ
  hi : ℝ
  target : ℝ
  cap : ℝ → ℝ

def Band.span (z : Band) : Set ℝ := Set.Ico z.lo z.hi

structure Axis (P : Type) where
  side : Side
  temp : P → Temp

/-- Shape of taper and bin grid; scaled pitch `x` means magnitude `x * X`. -/
structure Scale where
  X : ℝ
  L : ℝ
  T : ℝ
  N : ℕ
  Δ : ℝ
  φ : ℝ

namespace Scale

variable (s : Scale)

def S (x : ℝ) := Real.exp (x * s.X)
def B (x : ℝ) := Real.exp (-(x * s.X))
def t := s.T / s.L
def align (x : ℝ) := ∃ k : ℕ, x * (s.N : ℝ) = k

/-- Core (plateau). -/
def core : Set ℝ :=
  {x | ∃ k : ℕ, x * s.N ∈ Set.Ico (k + s.φ) (k + 1 - s.φ)}

structure Good (J : ℝ) : Prop where
  X_pos : 0 < s.X
  L_pos : 0 < s.L
  T_pos : 0 < s.T
  XL : s.X = J * s.L
  XΔ : s.X = s.Δ * s.N
  N_pos : 0 < s.N
  width : s.Δ ∈ Set.Ioo 0 (1/10)
  fraction : s.φ ∈ Set.Ioo 0 (1/4)

end Scale

structure Band.Good (s : Scale) (z : Band) : Prop where
  lo : 1 ≤ z.lo
  nonempty : z.lo < z.hi
  lo_grid : s.align z.lo
  hi_grid : s.align z.hi
  target_pos : 0 < z.target
  cap_ok : ∀ x ∈ z.span, z.cap x ∈ Set.Ioc 0 2

variable {P : Type}

/-- One marker pair per site (a bin in a band, or axis at a prime). -/
structure Layout (i : Input P) (R A : Type) where
  s : Scale
  primes : Finset P
  band : R → Band
  axis : A → Axis P

namespace Layout

variable {i : Input P} {R A : Type} (l : Layout i R A)

/-- Maximum error from catalysts. -/
def cat := i.C * l.s.t
/-- Spectral error factor on (rank tally + main budget tally). -/
def spectral := i.kernel l.s.Δ l.s.φ * l.s.t

structure Good : Prop where
  scale : l.s.Good i.J
  band : ∀ r, Band.Good l.s (l.band r)
  axis : ∀ a, ∀ p ∈ l.primes, ((l.axis a).temp p).Good
  /-- At zero weight only vertical axes. -/
  axis_side : i.w = 0 → ∀ a, (l.axis a).side = .low
  /-- Small catalyst caps. -/
  small : l.cat < 1
  /-- Large integrated age on first bin. -/
  seed : ∃ r, (l.band r).side = .low ∧
    i.C < l.s.Δ / 2 * (l.s.t * (l.band r).cap (l.band r).lo * l.s.S (l.band r).lo)

def q (p : P) := i.len p / l.s.X

/-- Local demand multiplier for multiplier `m` and experiment weight `ω`. -/
def D (p : P) (m ω : ℝ) := m / (ω * i.len p * l.s.L * l.s.t^2)

/-- Any possible relative temp on bin, with optional requirement to lie on core.
Written closed in x per bin. -/
structure Valid (r : R) (mustCore : Bool) (x : ℝ) (t : Temp) : Prop where
  span : x ∈ Set.Icc (l.band r).lo (l.band r).hi
  weights : l.s.T * l.s.S x * t.W ∈ Set.Icc (l.band r).target
    (i.stretch l.s.Δ * (l.band r).target)
  thermal : ∃ x₀ ∈ (l.band r).span,
    (x - x₀) * l.s.X ∈ Set.Icc 0 l.s.Δ ∧
    t.τ ∈ Set.Icc 0 ((l.band r).cap x₀) ∧ (mustCore → t.τ = (l.band r).cap x₀)

def Req (r : R) (mustCore : Bool) (x : ℝ) : Prop :=
  x ∈ (l.band r).span ∧ (mustCore → x ∈ l.s.core)

/-- Caps on coefficients in total tally (rank plus main budget). -/
def bandCap (r : R) :=
  (1 + l.s.B 1) * i.stretch l.s.Δ * (l.band r).target

def axisCap (a : A) (p : P) :=
  i.len p * l.s.t * ((l.axis a).temp p).W

end Layout

end OAI.NumberTheory.Langlands.BlochKato.Test
