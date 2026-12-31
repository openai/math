module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cohomology
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-! # Galois representations of smooth proper varieties in characteristic zero -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open NumberTheory.Langlands

open CategoryTheory

variable [Cohomology] [FiniteDimensionality]
variable {K : Type} [Field K] [CharZero K]
variable (X : Var K) (l : ℕ) [Fact l.Prime] (i : ℕ)

/-- Constant Q_l-bar coefficients. -/
def rep : FRep (QpBar l) (AbsGal K) :=
  (X.realization l i (AlgClosure K)).baseChange (QpBar l)

variable {X} {Y Z : Var K}

def repMap (f : X.obj ⟶ Y.obj) : (Y.rep l i).Hom (X.rep l i) :=
  FRep.Hom.baseChange (QpBar l) (pull l i (AlgClosure K) f)

lemma repMap_id :
    repMap l i (𝟙 X.obj) = Representation.IntertwiningMap.id _ := by
  unfold repMap
  rw [pull_id]
  exact FRep.Hom.baseChange_id _ _

lemma repMap_comp (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    repMap l i (f ≫ g) = (repMap l i f).comp (repMap l i g) := by
  unfold repMap
  rw [pull_comp]
  exact FRep.Hom.baseChange_comp _ _ _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
