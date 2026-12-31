module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.DensityTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SobolevFlow
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4.Spatial
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.RecognitionTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.Harmonic
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Density
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4.RegularEvolution
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileRecognition
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceEstimates

/-! # Spaces, profiles and recognition (§§2, 7)

We instantiate the space and flow theories used in Paper V, including
`DenseTheory` and `RecognitionTheory`.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization

instance instSpaceTheory : SpaceTheory := SpaceProof.proof

instance instFlowTheory : FlowTheory := L4.proof

instance instDenseTheory : DenseTheory := proveDenseTheory

instance instRecognitionTheory :
    RecognitionTheory := recognitionTheory

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization

end
