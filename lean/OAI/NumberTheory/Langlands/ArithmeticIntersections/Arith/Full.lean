module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Slopes and fullness

`Compatible R`: (untilted) slope convolution. Includes `NeutralTensor` as convenient
redundant field.

`Full R` = full, in the sense of Definition `amb:ambient`: density, completeness of
torsion lattices and untilted slope convolution. If you also need trimming, use `Trimmed R`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory

namespace Bundle

variable {R : Arith} [Coherent R] (A : R.Bundle)

abbrev hn := A.degree.hn

/-- Slope law in total units. -/
abbrev slope := A.hn.law

end Bundle

class Compatible (R : Arith) : Prop extends Coherent R, NeutralTensor R where
  convolution (A B : R.Bundle) : (A.tensor B).slope = A.slope ∗ B.slope

class Full (R : Arith) : Prop extends Compatible R, Complete R, IsDense R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
