module

public import OAI.NumberTheory.Langlands.AcToCategory
public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.Tri

/-! Relations in the presentation of the derived category. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Db

open _root_.CategoryTheory

-- local compatibility instance here to avoid depending on CatRat for the moment
@[instance_reducible]
def linearA (A : Ac.{0}) [QLinear A] : Linear ℚ A where
  homModule X Y := inferInstanceAs (Module ℚ (Mor X Y))
  smul_comp _ _ _ q f g := Mor.qsmul_seq q f g
  comp_smul _ _ _ f q g := Mor.seq_qsmul f q g

attribute [local instance] linearA

variable (A : Ac.{0}) [QLinear A]

/-- Total of a short exact sequence: two iterated cones. -/
def Total (T : (cpx A).Obj) : Prop :=
  ∃ (X Y Z : A) (f : Mor X Y) (g : Mor Y Z) (B : (cpx A).Obj)
    (u : (cpx.ι A).obj Y ⟶ B) (v : B ⟶ (cpx.ι A).obj Z) (w : (cpx.ι A).obj Z ⟶ T),
    ShortA f g ∧ (cpx A).triCat.tri ((cpx.ι A).map f.cat) u ∧
      u ≫ v = (cpx.ι A).map g.cat ∧ (cpx A).triCat.tri v w

end OAI.NumberTheory.Langlands.DG.Db
