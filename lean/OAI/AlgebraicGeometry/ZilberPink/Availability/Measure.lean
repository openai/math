module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Shift
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Rules

/-!
# Measurement rules (§F2, §L)

Shift direction: enlarging D shifts the read-out band to the right.
The wide-band rule includes both pull and push under split conditions.
The active and dormant split-retraction polynomials there do not affect
the width required. Only the gauge/level budget does.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

/-- Bounded band for a rule. -/
abbrev Valid (k : ★ℝ) (J : Band) := J.Bounded (sLog k)

/-- Bounded and covers [-n,n] in rounded units. -/
def Wide (k : ★ℝ) (n : ℕ) (J : Band) := Valid k J ∧ J.Holds (sLog k) n

open ValuedLattice

structure BandSelector (k β : ★ℝ) (v : ℕ) (N : ℕ → ℕ) (b : ValuedLattice (sLog k)) where
  huge : Huge k
  limited : Limited β
  pos : 0 < st β
  upper : st β < 1
  η : ★ℝ
  η_lo : 1 - trim β ≤ η
  η_hi : η ≤ 1
  run {i : Type} [DecidableEq i] [Fintype i] [FrameIx i] (J : Band) : Case i → b.Obj (J.line i)

  window {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {J K} {X : Case i} :
    Valid k J → K ≤ J → X.Good k →
    restrict K (run J X) = run K X

  size {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {m J} {X : Case i} :
    Wide k (N m) J → X.Costs k m →
    ValuedLattice.size (run J X) = 2 * (Fintype.card i * J.right (sLog k) + X.score k η)
  cold {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {m J} {X : Case i} :
    Valid k J → X.Costs k m → J.right (sLog k) ≤ -(N m : ★ℝ) → run J X = ⊥
  hot {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {m J} {X : Case i} :
    Valid k J → X.Costs k m → (N m : ★ℝ) ≤ J.left (sLog k) → run J X = ⊤

  marker_cold {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {J} : Valid k J → J.right (sLog k) ≤ 0 → run J (Case.marker i) = ⊥
  marker_hot {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {J} : Valid k J → 0 ≤ J.left (sLog k) → run J (Case.marker i) = ⊤

  stable {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {J} {X Y : Case i} :
    Valid k J → X.Good k → Y.Good k → X.NearCases k β v Y →
    run J X = run J Y

  arr {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {j : Type} [DecidableEq j] [Fintype j] [FrameIx j]
    {J} {X : Case i} {Y : Case j} {f : Matrix j i (★ℤ)} :
    Valid k J → X.Good k → Y.Good k → X.Carries k Y (f.map zReal) →
    Arr (J.zMap f) (run J X) (run J Y)
  sum {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {j : Type} [DecidableEq j] [Fintype j] [FrameIx j]
    {J} {X : Case i} {Y : Case j} :
    Valid k J → X.Good k → Y.Good k →
    run J (X.sum Y) = pair (run J X) (run J Y)

  shift {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {J} {X : Case i} {n : ★ℤ} :
    Valid k J → X.Good k → Limited (level (sLog k) n) →
    run J (X.shift n) =
      pull (Band.rise (ixOf i) J (J.shift n)) (run (J.shift n) X)

/-- Two-flag measurement. `v` = stability threshold for active noise (exp(−vk)).
`N` = band margin as a function of level/gauge budget. -/
structure Measure (k β : ★ℝ) (v : ℕ) (N : ℕ → ℕ) (b : ValuedLattice (sLog k))
    extends BandSelector k β v N b where
  into {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {j : Type} [DecidableEq j] [Fintype j] [FrameIx j]
    {m J} {X : Case i} {Y : Case j} {f : Matrix j i (★ℤ)} :
    Wide k (N m) J → X.Costs k m → Y.Costs k m →
    X.Into k β Y (f.map zReal) →
    pull (J.zMap f) (run J Y) = run J X
  onto {i : Type} [DecidableEq i] [Fintype i] [FrameIx i]
    {j : Type} [DecidableEq j] [Fintype j] [FrameIx j]
    {m J} {X : Case i} {Y : Case j} {f : Matrix j i (★ℤ)} :
    Wide k (N m) J → X.Costs k m → Y.Costs k m →
    X.Onto k β Y (f.map zReal) →
    push (J.zMap f) (run J X) = run J Y

end OAI.AlgebraicGeometry.ZilberPink.Availability
