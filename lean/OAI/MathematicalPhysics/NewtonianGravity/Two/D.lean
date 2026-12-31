module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.DSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Estimate
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Sync.Placement
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Approx
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Machine
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Force.Analysis
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Period
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth.Seed
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Depth.Highway
import OAI.MathematicalPhysics.NewtonianGravity.Two.D.Endgame

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.D

public theorem spec (u : U.Spec) (sync : Sync.Spec) (place : Sync.CanPlace)
    (estimates : Sync.Estimate) (renew : Renewal.Spec)
    (equiv : Symp.EquivApprox) (kick : KickApprox) : Spec := by
  have model := modelSupply u
  refine @endgame (fun av polished => ?_) model equiv kick
  have depth := Depth.sessions (Depth.seed place model) (Depth.highway estimates)
    estimates sync renew polished
  exact Period.playback (Force.spec Force.scoreSpec) depth

end OAI.MathematicalPhysics.NewtonianGravity.Two.D
