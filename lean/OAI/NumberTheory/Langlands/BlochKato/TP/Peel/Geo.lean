module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Postage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Comb

/-!
# AV Peel: digit coding contract

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type}

/-- Choice of good teeth. For each input column, integer digit weights and
per-tooth binary bits. -/
structure Code (c : Comb K) (J : Type) where
  good : Finset c.I
  z : ℕ → J → ℤ
  bit : ℕ → J → c.I → Bool

namespace Code

variable {c : Comb K}

def piece (a : Code c J) (p : ℕ) (j : J) (b : Bool) : Profile K :=
  ∑ i ∈ a.good.filter (fun i => a.bit p j i = b), c.F i

def total (a : Code c J) : Profile K := ∑ i ∈ a.good, c.F i

/-- Quantitative code for integer samples in one output row, at frequency n.

* Good teeth retain the required y-moment.
* Samples decompose in O(n) digits with weights decaying exponentially
  (scale `2^(20*n) / sqrt h`).
* Coupon and cutoff for each digit. The y-read through k covers the
  x-read (through h, accommodating coupon fee) jointly with the seam.
-/
structure OK (a : Code c J) (sample : J → c.I → ℤ) (n h L : ℕ) (μ : ℝ) : Prop where
  enough : μ + 1 / (L:ℝ) ≤ a.total.moment
  bounded : c.P.moment ≤ L
  split (j) (i) (hi : i ∈ a.good) :
    sample j i = ∑ p ∈ Finset.range (40*n), if a.bit p j i then a.z p j else 0
  decay {p} (hp : p < 40*n) (j) :
    |(a.z p j : ℝ)| ≤ (L:ℝ) * 2^(20*n) * Real.exp (-(p:ℝ)/100) / Real.sqrt h
  fee {p} (hp : p < 40*n) (j) :
    ∃ (f : ℝ) (k : ℕ),
      Coupon (a.piece p j false) (a.piece p j true) f ∧
      f ≤ (L:ℝ) * h * (p+1:ℝ)^10 ∧
      1 ≤ k ∧ k ≤ L * (p+1)^10 ∧ k ≤ (n+1)^30 ∧
      Covered c.P (ink K (h+f)) (ink K k)

end Code

/-- Code exists on this row at the stated parameters. -/
def Pattern (c : Comb K) (sample : J → c.I → ℤ) (n h L : ℕ) (μ : ℝ) : Prop :=
  ∃ a : Code c J, a.OK sample n h L μ

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
