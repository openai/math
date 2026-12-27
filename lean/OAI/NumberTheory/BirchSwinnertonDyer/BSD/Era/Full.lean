module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted.SonarWeighted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.API


namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Abelian Sonar.Weighted

public theorem BSD.Era.counts {A : Points ℚ} (h : A.IsAV) (hd : A.dim = 1) :
    Result A (ordinary A) (Real.log 2 / 2) ∧
    (0 < A.B ∧ A.euler.HasLeading A.rank A.B) := by
  let := BSD.Common.EC.halfPlane
  exact ⟨BSD.Era.weighted h hd, BSD.Era.data h hd⟩

end OAI.NumberTheory.BirchSwinnertonDyer
