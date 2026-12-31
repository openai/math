module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.GlossRequest

/-!
# Publishing predicates on the world

See P4, start. The predicate
assigns *all requirements simultaneously to this same date*.
Extra provenance supplement to deployments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith Mixed BX Suite FundamentalCurve LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

/-- The house is literal. And even the Mixer used is the one from touring
with that joint marking. No uniqueness claimed. -/
def glossy (a : GlossRequest) : Set HalfDay :=
  {t | ∃ (D : Edition t.W.B t.W.P a.C a.u) (x : Raw t.W.B t.W.P), JointGloss D x ∧ a.want D x ∧
    t.W.f.house = D.physical ∧
    (∀ p, t.W.center p = (x.archive p).central) ∧
    t.W.f.SuitableInk (x.marking ⊔ editionMark D) ∧
    t.W.toOlympus.MixesWith (x.marking ⊔ editionMark D)}

end OAI.NumberTheory.Langlands.ArithmeticShtukas
