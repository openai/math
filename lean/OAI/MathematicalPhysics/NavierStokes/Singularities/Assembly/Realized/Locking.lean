module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Solo
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.DeployLaunch
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Echo.ApertureEstimates
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Fares.PacketTransport
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.GI.DifferenceJets
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Glow.SlotSensitivity
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon.FrontProof
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Horizon.PoseProof
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sparks
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Writing
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.MeterBoot
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Meter.Tests
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Motion.Kinematics
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Normalization
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Prism.Scenes
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Recovery.Instant
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.ReheatUpgrade
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay.Output
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay.Settle
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Renew
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantCast
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.SecantClosure
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Construction.Produce
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Assemble


open OAI.MathematicalPhysics

@[expose] public noncomputable section

-- Launch
realize_step Solo NavierStokes.ReturningProfiles.Locking.launch

-- Bill the slot
realize_step Solo NavierStokes.ReturningProfiles.Locking.Horizon.stage_step
realize_step Solo NavierStokes.ReturningProfiles.Locking.Horizon.front_step
realize_step Solo NavierStokes.ReturningProfiles.Locking.Fares.close
realize_step Solo NavierStokes.ReturningProfiles.Locking.Relay.dock
realize_step Solo NavierStokes.ReturningProfiles.Locking.Reheat.upgrade
realize_step Solo NavierStokes.ReturningProfiles.Locking.spark
realize_step Solo NavierStokes.ReturningProfiles.Locking.Relay.sail
realize_step Solo NavierStokes.ReturningProfiles.Locking.write
realize_step Solo NavierStokes.ReturningProfiles.Locking.Glow.radiance
realize_step Solo NavierStokes.ReturningProfiles.Locking.Relay.issue
realize_step Solo NavierStokes.ReturningProfiles.Locking.Relay.report

-- Chord estimates and port improvement
realize_step Solo NavierStokes.ReturningProfiles.Locking.Prism.develop
realize_step Solo NavierStokes.ReturningProfiles.Locking.Echo.license
realize_step Solo NavierStokes.ReturningProfiles.Locking.Prism.project
realize_step Solo NavierStokes.ReturningProfiles.Locking.sensitivity
realize_step Solo NavierStokes.ReturningProfiles.Locking.cast_step

-- Physical comparison
realize_step Solo NavierStokes.ReturningProfiles.Locking.Motion.license
realize_step Solo NavierStokes.ReturningProfiles.Locking.GI.agreement
realize_step Solo NavierStokes.ReturningProfiles.Locking.Recovery.recover
realize_step Solo NavierStokes.ReturningProfiles.Locking.Meter.pack
realize_step Solo NavierStokes.ReturningProfiles.Locking.Meter.tune
realize_step Solo NavierStokes.ReturningProfiles.Locking.Renew.recipe

-- Normalization and exponential locking
realize_step Solo NavierStokes.ReturningProfiles.Locking.lock

-- To the record
realize_step Solo NavierStokes.ReturningProfiles.Construction.record
realize_goal Solo NavierStokes.ReturningProfiles.Construction.LegendTheory
