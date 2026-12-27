module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace AV

/-- The φ-map of a line bundle whose symmetrization is ample. -/
theorem exists_phi_polarization {K : Type} [Field K] (A : AV K)
    (L : LineBundle A.space)
    (h : (L * L.pull (-𝟙 A.toGS).space).IsAmpleClosed) :
    ∃ f : A.Hom A.dual, IsPolarization f ∧
      Nonempty ((A.poincare.diagonal f).Iso (L * L.pull (-𝟙 A.toGS).space)) ∧
      ∀ {F : Type} [Field F] (a : K →+* F) (y : A.pt a), f.app a y = 0 →
        Nonempty ((L.bc a).Iso ((L.bc a).pull ((A.bc a).translate y))) := by
  exact A.exists_phi_polarization_impl L h

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
