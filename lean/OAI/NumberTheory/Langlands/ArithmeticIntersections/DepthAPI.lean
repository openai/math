module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Red
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Slot depth API

Bounds and exactness for the radial kernel after reduction.

* The upper depth captures loss (ordinary and at every evaluation).
* Up to an age error (window duration divided by local aperture rate)
  the range and kernel are the expected age tails.

This file is an API assumption. Its proof (period triangles) goes in
another block.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

namespace Tape

variable (t : Tape P L)

/-- Tail after age `c` (kernel of restriction to the smaller age).
Saturated at 0 and full age. -/
def ageTail (p : Nat.Primes) (B : Box L) (w a b c : ℝ) :
    Sb (P.reduce p a b (t.S B w).obj) :=
  if h : 0 < c then
    (t.resR p B ⟨B.band,min c B.age,lt_min h B.pos⟩ w a b).ker
  else ⊤

structure Depth : Prop where
  /-- Capture of loss at the upper endpoint. -/
  capture {p} (hp : p ∈ t.uses) (B : Box L) {u w : ℝ} (le : u ≤ w) :
    (P.place p).CapturesLoss (t.radS p B u w) (B.upperDepth p (w-u))
  /-- Kernel length at every evaluation, beyond the upper depth. -/
  len_ker {p} (hp : p ∈ t.uses) (e : (P.place p).Eval) (B : Box L)
      {u w : ℝ} (le : u ≤ w) {a b : ℝ} (dep : B.upperDepth p (w-u) ≤ b-a) :
    e.len (t.radSR p p B u w a b).ker.obj = t.mult * B.moment * (w-u)
  /-- Age estimates: range between tails at ages `s±δ`; kernel between
  tails at ages `full - s ± 2δ`. Any `δ` paying for the window. -/
  age {p} (hp : p ∈ t.uses) (B : Box L)
      {u w : ℝ} (le : u ≤ w) {s} (step : w-u = s * logPrime p)
      {a b : ℝ} (win : a ≤ b) {δ} (dep : b-a ≤ δ * logPrime p * B.band.lower) :
    let f := t.radSR p p B u w a b
    t.ageTail p B w a b (s+δ) ≤ f.range ∧
    f.range ≤ t.ageTail p B w a b (s-δ) ∧
    t.ageTail p B u a b (B.age-s + 2*δ) ≤ f.ker ∧
    f.ker ≤ t.ageTail p B u a b (B.age-s - 2*δ)

end Tape

/-- Depth API assumption. -/
class HaveTapeDepth : Prop where
  result {R : Arith} [LengthComplete R.G] {P : PrimePlaces R}
    {L : ℝ} {t : Tape P L} : t.Valid → t.Depth

lemma Tape.Valid.depth [HaveTapeDepth] [LengthComplete R.G] {t : Tape P L}
    (ht : t.Valid) : t.Depth :=
  HaveTapeDepth.result ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections
