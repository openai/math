module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Antenna
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Instance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Instance

/-!
# Accessor lemma revealing the implementation
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN

public theorem released (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    bandKit K = release K := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN
