module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.EulerGrowth


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real
open BSD.P3.Potential BSD.Common

namespace BSD.P5.Behavior

variable {ι : Type*} [Euler.Base ι] {E : Euler ι}

theorem D_growth (v : ι) (h : (E v).Monic) :
    FiniteGrowth (fun z => log ‖E.D v z‖) ∧ Normalized (fun z => log ‖E.D v z‖) := by
  exact D_growth_proof v h

theorem DS_growth (S : Finset ι) (h : ∀ v ∈ S, (E v).Monic) :
    FiniteGrowth (fun z => log ‖E.DS S z‖) ∧ Normalized (fun z => log ‖E.DS S z‖) := by
  exact DS_growth_proof S h

end BSD.P5.Behavior

end OAI.NumberTheory.BirchSwinnertonDyer
