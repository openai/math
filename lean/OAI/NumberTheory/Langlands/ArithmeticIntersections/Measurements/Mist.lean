module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Play
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Finite Gaussian flag conditions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open Arith MeasureTheory ProbabilityTheory
open scoped NNReal Ac

variable {R : Arith} [Coherent R]
variable {H X Y Z : R.Bundle}

/-- Clear Gaussian flag. -/
structure Pure (x : BFlag X) (a : ℝ≥0) : Prop where
  lit t : X.Clear (x.ge t)
  law : x.law = gaussianReal 0 a

/-- Approximate Gaussian flag. -/
structure Vapor (x : BFlag X) (a : ℝ≥0) (ε : ℝ) : Prop where
  lit t : X.Clear (x.ge t)
  law : levyProkhorovDist x.law (gaussianReal 0 a) ≤ ε
  bound : dist x 0 ^ 2 ≤ ↑a + ε

def lhs (x : BFlag (H.tensor X)) (Y : R.Bundle) : BFlag (H.tensor (X.tensor Y)) :=
  (R.wireSys.rkCyl12 Y.gen).mapScore2 x

def rhs (X : R.Bundle) (y : BFlag (H.tensor Y)) : BFlag (H.tensor (X.tensor Y)) :=
  (R.wireSys.rkCyl13 X.gen).mapScore2 y

def direct (e : IsoA X.gen Y.gen) (x : BFlag (H.tensor X)) : BFlag (H.tensor Y) :=
  R.wireSys.slide ((IsoA.refl H.gen).tensor e) x

/-- Exact test: Gaussian laws, clear, and independent addition along e. -/
structure Bead (x : BFlag (H.tensor X)) (y : BFlag (H.tensor Y)) (z : BFlag (H.tensor Z))
    (a b c : ℝ≥0) (e : IsoA (X.tensor Y).gen Z.gen) : Prop where
  px : Pure x a
  py : Pure y b
  pz : Pure z c
  pair : (lhs x Y).pairLaw (rhs X y) = (gaussianReal 0 a).prod (gaussianReal 0 b)
  add : direct e (lhs x Y + rhs X y) = z

/-- Approximate test along an arrow inducing an isomorphism. -/
structure Drop (x : BFlag (H.tensor X)) (y : BFlag (H.tensor Y)) (z : BFlag (H.tensor Z))
    (a b c : ℝ≥0) (f : Mor (X.tensor Y).gen Z.gen) (ε : ℝ) : Prop where
  px : Vapor x a ε
  py : Vapor y b ε
  pz : Vapor z c ε
  pair : levyProkhorovDist ((lhs x Y).pairLaw (rhs X y))
    ((gaussianReal 0 a).prod (gaussianReal 0 b)) ≤ ε
  add : ∃ e : IsoA (X.tensor Y).gen Z.gen, e.hom = f ∧
    dist (direct e (lhs x Y + rhs X y)) z ≤ 2 * ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
