module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Elliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.FromHalf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.API

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

public theorem ellipticRecovery : EllipticRecovery := by
  exact @ellipticRecovery_of_halfPlane BSD.Common.EC.halfPlane

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
