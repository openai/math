module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationExists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

variable {K : Type} [Field K] {A : AV K} {f : A.Hom A.dual}

theorem IsPolarization.isIsogeny (h : IsPolarization f) : f.IsIsogeny := by
  exact polarization_isIsogeny_impl h

theorem isogenous_dual (A : AV K) : A.toGS.Isogenous A.dual.toGS :=
  let ⟨_,h⟩ := A.exists_isPolarization
  h.isIsogeny.isogenous

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
