module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ActionA.Measured

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} (m : Map R S)

/-- Specialization action: all old generic coefficients act on fresh torsion,
recovering the tensor action on old coherents. -/
structure Spec where
  act : ActionA m.Disj R.G
  coherent : act.Coherent
  measured : act.IsMeasured
  reduction : m.disjAction.ModData (act.restrict R.ηT) (AF.id _)

/-- Specialization is available from dense, trimmed source and
torsion-lattice-complete target. -/
class SpecAPI : Prop where
  exists_spec {R S : Arith} (m : Map R S) [IsDense R] [Trimmed R] [Complete S] :
    Nonempty m.Spec

namespace Spec

variable {m} (s : m.Spec)

def move (X : m.Disj) (A : R.C) : IsoA (s.act X (R.η A)) (m.disjAction X A) :=
  s.reduction.move X A

theorem natural {X Y : m.Disj} {A B : R.C} (f : Mor X Y) (g : Mor A B) :
    s.act.map f (R.η.map g) ≫ₐ (s.move Y B).hom =
      (s.move X A).hom ≫ₐ m.disjAction.map f g :=
  s.reduction.natural f g

/-- Underlying coherent object is just a tensor for old coherent coefficients. -/
def tensor (X : m.Disj) (A : R.C) :
    IsoA (m.disjIncl (s.act X (R.η A))) (m.disjIncl X ⊗ₒ m.c A) :=
  m.disjIncl.iso (s.move X A)

theorem tensor_nat {X Y : m.Disj} {A B : R.C} (f : Mor X Y) (g : Mor A B) :
    m.disjIncl.map (s.act.map f (R.η.map g)) ≫ₐ (s.tensor Y B).hom =
      (s.tensor X A).hom ≫ₐ m.disjIncl.map f ⊗ₐ m.c.map g :=
  congrArg m.disjIncl.map (s.natural f g)

end Spec

/-- A choice of specialization action. -/
def specialization [SpecAPI] [IsDense R] [Trimmed R] [Complete S] : m.Spec :=
  Classical.choice (SpecAPI.exists_spec _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
