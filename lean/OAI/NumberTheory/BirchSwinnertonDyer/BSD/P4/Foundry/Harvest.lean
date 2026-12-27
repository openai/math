module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.High


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry

open P2 Mixed

variable (R : Realization) [R.World]

public theorem harvest {T : Set ℝ} (hT : T.Countable) :
    ∃ L : Model R, L.Full ∧ T ⊆ L.axes :=
  let ⟨_,m,h⟩ := ModelPlan.exists_rich hT
  let ⟨_,k,e⟩ := grand R m
  ⟨_,e.full (bud R) (flags R), h.trans k.axes⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry
