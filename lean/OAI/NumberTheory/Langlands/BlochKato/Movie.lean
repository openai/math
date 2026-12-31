module

public import OAI.NumberTheory.Langlands.Reel.Hidden
public import OAI.NumberTheory.Langlands.ReelRoll
public import OAI.NumberTheory.Langlands.Reel.Quality
public import OAI.Analysis.Langlands.Age.Score.Atom

/-!
# Arithmetic input to both energy arguments

`Movie` packages all widths at once. In SR we use one such package
throughout, even when varying the anchor. The *arithmetic* existence
theorem has further clauses:

* realization (displacement and goodness),
* encoder certificates in p-adic Hodge theory,
* input representation and its L-order (SR).

The further clauses are not needed in energy endgames once the square
and its calibration and catalyst properties have been obtained.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter
open scoped Topology

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

/-- Arithmetic package, block dimension `n`, extension count `m`. -/
structure Movie (n m : ℕ) where
  C : Reel K
  D : Hub
  F : C.Film D
  τ : C.Tint D n
  Y : C.Hidden D n m
  /-- Fixed Tate twist budget. -/
  d : ℕ
  /-- Choice of encoder for every finite upper bound on colors. -/
  enc : ℕ → C.Encoder D.ℓ

namespace Movie

variable {K} {n m : ℕ}

/-- Common arithmetic properties. -/
structure Sound (B : Movie K n m) : Prop where
  pos : 0 < m
  quality : B.C.Quality B.D.ℓ
  film : B.F.Valid
  tint : B.τ.Valid B.d
  hidden : B.Y.Valid B.τ
  palette (N : ℕ) : B.Y.Palette B.F B.τ (B.enc N) B.d N

/-- Arithmetic input for SW (zero and positive geometric weight).
No hypothesis that `det(1-V)` is not identically zero is needed.
For positive geometric weight, axis readings are supplied with one
common denominator at the prime. -/
structure SW (B : Movie K n 1) : Prop extends Sound B where
  weight : B.τ.w ≤ 0
  mask : B.C.hue ≤ B.C.mask
  nontrivial : B.τ.w = 0 → ∃ l, B.C.paint l = 1 ∧ B.τ.T l ≠ 1
  connected : B.τ.w = 0 → IsConnected (B.τ.T '' {l | B.C.paint l = 1})
  recovers : B.Y.Recovers
  positive (hw : B.τ.w < 0) (p : Nat.Primes) (hp : p ∈ B.C.split) :
    ∃ a : ℕ, 0 < a ∧ ∀ k, ∃ R : B.C.Pair B.D n 1 k, B.Y.Splits B.τ p a R

/-- Anchor at a single prime, with coverage probability δ. -/
structure Anchor (B : Movie K n m) (δ : ℝ) (p : Nat.Primes) : Prop where
  good : p ∈ B.C.good
  pairs (k) : ∃ R : B.C.Pair B.D n m k,
    B.Y.Splits B.τ p 1 R ∧ R.Pivot ∧ R.Recovers δ p
  tiny (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ f : B.C.A k,
      (phaseMeasure (B.C.G k) p).real {w | B.C.record k (B.C.flag k w) = f} < ε

/-- Arithmetic input for SR at normalized atomic mass b. -/
structure SR (B : Movie K n m) (S : Roll K) (b : ℝ) : Prop extends Sound B where
  weight : B.τ.w = 1
  mask : B.C.mask.d = 1
  pivot : B.Y.Pivot B.τ
  anchors : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, ∃ p, B.Anchor δ p ∧ t < logPrime p
  nonneg : 0 ≤ b
  atom : (B.C.baseScore S).AtomLaw B.τ.T b

end Movie
end OAI.NumberTheory.Langlands.BlochKato
