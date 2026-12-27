module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Binding

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

theorem reporter_of_halfPlane [BSD.Common.EC.HalfPlane] : Reporter := by
  exact ⟨report_of_halfPlane⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
