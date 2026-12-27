module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.API

/-! # Ambiguity in nearby poles -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

theorem poleAmbiguity : PoleAmbiguity := @poleAmbiguity₁ BSD.Common.EC.halfPlane

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
