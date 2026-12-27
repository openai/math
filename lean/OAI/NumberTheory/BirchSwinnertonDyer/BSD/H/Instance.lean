module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Antenna

/-!
# Kit implementation

Thin file separating the heavy implementation from downstream.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

public noncomputable def bandKit (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] :
    BandKit K := by
  exact BN.release K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
