module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.PanesLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Licensed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Batch.Menu

/-!
# Arithmetic comparison theorem (measurements:N:pf)

Reward vocabulary. Compare Pricing/Answers in `../PanesLaw`.

For the sensor data and charges see `PF/Wide`. Common origin at
the terminal. Background restriction with nonpositive cost enters
via the generic inequality under further tensoring (i.e. probe
inequality). Abstraction also used in Wide; see there for port gates.

Price conclusion even with bounds in place of exact prices.
Means evaluated on bounded functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Horiz

open Filter _root_.NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

open PF PF.Wide Arith
open scoped PrimeCentral

variable [VerticalSystem]
  {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
  {N : Type} [Nontrivial N] {X : Roster B N}
  {I : Type}

/-- Venue for the packet comparison. -/
def venue (S : Station X) (M : PF.Market S.samples) [M.Law]
    (a : Apt N) (tripod : Nonempty (Fin 3 ↪ N))
    (fields : Set GField) : Venue :=
  ⟨N,tripod,a,S.samples,M,fields⟩

/-- Sampling with a bounded real minorant on a positive-mass set;
measured data have bounded majorants. -/
structure Sample (S : Station X) (E : Finset Nat.Primes) where
  p : Nat.Primes
  mem : p ∈ E
  A : Set (X.world p)
  mass : 0 < (X.μ p).mass A
  z : ℝ
  pos : 0 < z
  f : X.world p → ℝ
  bounded : HasBound f
  F : ∀ q, X.world q → ℝ
  bounds : ∀ q ∈ E, HasBound (F q)

def Sample.av₀ {S : Station X} {E} (d : Sample S E) :=
  X.μ d.p (d.A.indicator d.f) / (X.μ d.p).mass d.A

def Sample.total {S : Station X} {E} (d : Sample S E) :=
  ∑ p ∈ E, X.μ p (d.F p)

set_option backward.isDefEq.respectTransparency.types false in
/-- Price data (before choosing statistical and sampling budgets).
Writes request records in both backgrounds. Redundant copies
may also be present within plays. -/
structure Input (S : Station X) (a : Apt N) (r : I → Request) where
  L : Type
  [finite : Finite L]
  x : Play B N L
  y : Play B N L
  b : Batch N L
  requests : ∀ i, Signal (r i) L

attribute [instance] Input.finite

namespace Input

variable {S : Station X} {a : Apt N} {r : I → Request} (d : Input S a r)

structure Valid (E : Finset Nat.Primes) : Prop where
  supporting : d.x.Integral
  measured : d.y.Integral
  restrict : X.generic.ofTrial (d.x.paint 0) ≤
    X.generic.ofTrial (d.y.paint ((E.card : ℝ)⁻¹).toNNReal)
  sensors : d.b.Valid

def left := d.b.grow S.samples (S.play d.x)
def right := d.b.grow S.samples (S.play d.y)
def supporting := read S.samples a d.requests d.left
def measured := read S.samples a d.requests d.right 1

def enhanced :=
  S.play d.x 1 * extensions S.samples a d.requests 1

/-- Generic price L, in extended reals. Score perturbations have
`(φ g).2 = 0` for all g (this component would perturb intercepts). -/
def stats := d.b.price S.samples d.enhanced

def Sampled {E} (s : Sample S E) :=
  (∀ i ∈ s.A, (s.f i : EReal) ≤ (d.supporting s.z s.p i).price) ∧
  (∀ p ∈ E, ∀ i, (d.measured p i).price ≤ s.F p i)

/-- Statistical budget as for ordinary sensors, with tolerance Δ
(e.g., sum of `Signal.cost`). -/
def Admits (E : Finset Nat.Primes) (fee : ℝ) :=
  ∃ Δ, Tolerates S.samples a d.requests d.left Δ ∧
    d.b.Menu S.samples d.enhanced E Δ fee

end Input

/-- Rewards for which we seek height coverage, at fixed E and requests.
E.g., can require coverage for all allowed inputs (strong bound,
even with minorant/majorants), or just ones where prices are finite. -/
structure Reward (S : Station X) (a : Apt N) (E : Finset Nat.Primes) (r : I → Request) where
  d : Input S a r
  valid : d.Valid E
  s : Sample S E
  prices : d.Sampled s
  fee : ℝ
  budget : d.Admits E fee

def Reward.Bound {S : Station X} {a : Apt N} {E} {r : I → Request}
    (q : Reward S a E r) (Y : ∀ i, (r i).idx → Ridge.Report) :=
    (E.card / q.s.z) * q.s.av₀ ≤ q.s.total + q.fee +
      ∑ᶠ i, (r i).charge E.card (Y i)

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
