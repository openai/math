module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Batch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Parameters

/-!
# Interface for the scheduling theorem

This is the numerical part of the high sensor proof. We schedule arbitrarily small
but finitely many scales to cover dilation classes, controlling the total sensor cost.
The connection with number theory and prices is only through

* the prime excess at one regular scale (in the sense of `Primes.Scale`);
* Chebotarev lower bounds near zero for each of two weight functions;
* a cost bound for adding a single block of batches in a situation of surplus.

We normalize cost and budget by the number of lanes. In the second and third stages
each block will be just one batch. We'll use a fixed upper bound 3 on total incremental
cost; no need to optimize constants or prove the cost tends to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

/-- Radius for the high sensors. Does not vary as `s.m` tends to infinity. -/
def radius (P : ScaleParams) : Radius where
  outer := min (1 / 4) (P.c / 4)
  outer_pos := lt_min (by norm_num) (by have := P.c_pos; positivity)
  outer_small := min_le_left ..

/-- Lower bound on the weights. No rate, no uniformity in the band. -/
def Density (d : ℕ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ (B : Band) (c : ℝ), c < B.logLength / d →
    ∀ᶠ x in 𝓝[>] (0 : ℝ), c ≤ B.weight x w

/-- A situation of surplus: throughout the windows of all new batches, there is
enough combined weight in the two bands.

Here `s.core` is the paper's `L°`, from the low sensors. The `boost` band records
half-radius cores of some already installed high sensors. -/
structure Surplus (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ)
    (hist : Hist) (block : Block) (boost : Band) (gain lo hi : ℝ) : Prop where
  gain_ge : 2 ≤ gain
  lo_pos : 0 < lo
  hi_pos : 0 < hi
  bounds : ∀ b ∈ block, b.scale ∈ Set.Icc lo hi
  disjoint : Disjoint s.core.carrier boost.carrier
  backing : ∀ b ∈ block, ∀ t ∈ boost.carrier, backed (radius P) hist b.stage t
  cutoff : ∀ b ∈ block, ∀ x ∈ b.window (radius P), ∀ p,
    p ∈ s.core.primes x ∨ p ∈ boost.primes x → s.m < p.val
  enough : ∀ b ∈ block, ∀ x ∈ b.window (radius P),
    h + gain ≤ s.m * s.core.weight x wa + boost.weight x wb

/-- Cost bound for adding any new block with a surplus guaranteed throughout.
The budget `U` can depend on the whole prior history. Only its initial value
is specified. -/
def Step (s : Scale q P) (wa wb : Nat.Primes → ℝ) (h : ℝ) (cost : Hist → ℝ) : Prop :=
  ∀ hist, ∃ U : ℝ, (hist = [] → U ≤ budget s) ∧
    ∀ {block boost gain lo hi}, Surplus s wa wb h hist block boost gain lo hi →
      cost (block :: hist) ≤ cost hist + hi * U +
        8 * exp (-gain / 2) * block.length * (hi / lo)

/-- Desired property of a regular scale. -/
def Schedules (s : Scale q P) (d : ℕ) (C : ℝ) : Prop :=
  ∀ {wa wb : Nat.Primes → ℝ}, Density d wa → Density d wb →
    BandExcess s.b s.m q s.H s.core d wa →
    ∀ {cost : Hist → ℝ}, Step s wa wb (height s d C) cost →
      ∀ {ell : ℝ}, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
        ∃ hist, Covers (radius P) hist ell ∧ cost hist ≤ cost [] + 3

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
