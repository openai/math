module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization.Basic
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TangentDynamics
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectrumTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Real
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Transport
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Tangents.Shape
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinEstimates
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose.Dynamics
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose.Geometry
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingEquations
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ReturnSpectrum

/-! # Basins, spectrum and tangents (§7)

We assemble the tangent dynamics, tracking graphs, and basin theory used in Paper V.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization

instance instSpectrumTheory : SpectrumTheory := spectrumTheory

instance instPoseGeometry : PoseGeometry := Pose.pose_geometry

instance instTangentDynamics : TangentDynamics := Pose.tangent_dynamics

instance instTrackingGraphTheory :
    TrackingGraphTheory := trackingGraphTheory

instance instBasinTheory : BasinTheory := basinTheory

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization

end
