module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

theorem AV.exists_isPolarization {K : Type} [Field K] (A : AV K) :
    ∃ f : A.Hom A.dual, AV.IsPolarization f := by
  exact AV.exists_isPolarization_impl A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
