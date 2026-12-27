module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.Tower.DiscTowerProof

/-! # Discriminant scaling in unramified extension -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base

open Module _root_.Representation Representation

variable {p : Nat.Primes} (K L : Base p)
  [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)]

theorem permCount_tower (h : localRam K L = 1) (g : Gp p) (hg : g ∈ localInertia ℚ_[p]) :
    permCount L.iota.toMonoidHom.range g = finrank K L * permCount K.iota.toMonoidHom.range g := by
  exact Tower.permCount_tower K L h g hg

theorem discVal_tower (h : localRam K L = 1) :
    L.discVal = finrank K L * K.discVal := by
  exact Tower.discVal_tower K L h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
