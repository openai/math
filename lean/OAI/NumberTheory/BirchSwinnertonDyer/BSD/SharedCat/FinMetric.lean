module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthInf.FiniteMetric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Continuous

public section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory
open scoped ERankMetric

instance {C : Type u} [Category.{v} C] [Abelian C]
    [SubobjectComplete C] [LengthInf C] [LengthInf.Continuous C] :
    Length.Complete (LengthInf.Fin C) :=
  LengthInf.complete_fin_iff.mpr fun _ _ => inferInstance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
