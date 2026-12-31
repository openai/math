module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.LMS.Scalar

/-!
# Evaluation API

In EC arithmetic categories with infinitely many pairwise coprime places
(the second assumption abbreviation-free, also named `Arith.Abounds`),
the evaluation disintegration of any local system is closed under pastes.
Also package that the unit of each individual sample system is scalar.

Consequences (`LMS.Paste`, `LMS.Scalar`):
L² scalars correspond exactly to the place's unit points, and measurable
events modulo null sets correspond exactly to clopens.

Auxiliary towards Paper 1/2 etc. This doesn't include Maharam-type statements.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

class QevalAPI : Prop where
  paste [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
    {R : Arith} {Λ} (h : R.EC Λ)
    (hr : ∃ w : ℕ → R.Place, Pairwise fun i j => (w i).Coprime (w j))
    (v : R.Place) : v.sections.Paste
  unit [LMS.RevalueAPI.{0}] {R : Arith} {v : R.Place} (e : v.Eval) :
    e.system.UnitScalar

end OAI.NumberTheory.Langlands.ArithmeticIntersections
