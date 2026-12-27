module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ambiguity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Flight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Pole
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Relative

/-! # Ambiguity of finite observations -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

theorem ambiguity : Ambiguity := by
  exact (NoCert.parades fun E => (BSD.P6.Interpolation.via_twists_ranks E).1).ambiguity

theorem poleAmbiguity₁ [BSD.Common.EC.HalfPlane] : PoleAmbiguity := by
  exact (NoCert.parades fun E => (BSD.P6.Interpolation.via_twists_ranks E).1).poleAmbiguity

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
