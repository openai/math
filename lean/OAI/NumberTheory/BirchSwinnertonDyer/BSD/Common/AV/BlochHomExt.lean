module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

theorem AV.bloch_hom_ext {K : Type} [Field K] {A B : AV K}
    {ι κ : Type} [Finite ι] [Finite κ] {q : ι → A.dual.pts K} {r : κ → B.dual.pts K}
    {f g : A.bloch q ⟶ B.bloch r}
    (left : A.blochIncl q ≫ f = A.blochIncl q ≫ g)
    (right : f ≫ B.blochProj r = g ≫ B.blochProj r) :
    f = g := by
  exact (A.bloch_smoothExact q).hom_ext (B.bloch_smoothExact r) left right

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
