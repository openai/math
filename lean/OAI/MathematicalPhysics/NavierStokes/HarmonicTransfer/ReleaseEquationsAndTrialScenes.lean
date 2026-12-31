module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.CurrentPump
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTypes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

/-- What goes to populate a cylinder in the release solver.
In particular the lanes can already be solved before release consistency. -/
abbrev Scene := ElasticDrive.State × Mom × Skt × Skt

namespace FastPack

fast_stage Scene

-- Cache also for the domain and codomains in SceneRigLaw.
variable [Challenge]
fast_stage (Duo Scene)
fast_stage (Duo Skt)
fast_stage (Duo Ypk)

end FastPack

namespace Scene

variable [AxisymmetricTransport] [Vacuum] (s : Scene)

abbrev engine : ElasticDrive.State := s.1

/-- Moment increments of the cap pad (trial quantities; only mass and pressure used here). -/
abbrev cap : Mom := s.2.1

/-- Potential for the displacement of the outer interface ("wall"). -/
abbrev Xw := s.2.2.1

abbrev gr := s.engine.gr

/-- Increment in area at the inner interface, from `AxisymmetricTransport.iY`. Note that in the
Engine itself it's used as an increment from exactly one half, and similarly for
`iF` (in Engine, from zero). -/
abbrev diY := s.engine.diY

/-- Increment in inner flux datum. -/
abbrev iF := s.engine.iF

/-- Pressure correction to inner vacuum. This goes into the Engine;
it can account for e.g. change of reference for Neumann data. -/
abbrev ipCorr := s.engine.feed.ip

/-- Pressure correction to outer vacuum. -/
abbrev opCorr := s.2.2.2

/-- Pressure increment at inner interface. Following Engine, includes corrected
vacuum contribution but with K substitution (hence the bore mismatch). -/
abbrev bore := s.engine.bore

/-- Increment in area at outer interface. -/
def doY := red s.Xw

/-- Increment in outer flux datum, compatible by construction. -/
def doF := dt s.Xw + U • dz s.Xw

def oY := AxisymmetricTransport.oY + s.doY
def oF := AxisymmetricTransport.oF + s.doF

/-- Pressure increment at outer interface. -/
def dop := (ExteriorPotential.pressure .outer s.oY s.oF - AxisymmetricTransport.op) + s.opCorr

/-- Area increment throughout layer. Here and for pressure, common to
all lanes of a block (even if the background is not). On the cap block we
integrate from the wall inwards. On the two banks we copy from Engine. -/
def dY : Block → Ypk
  | .inner => liftY s.diY
  | .core => s.engine.dY .core
  | .spin => s.engine.dY .spin
  | .cap => liftY s.doY - uppY .cap s.cap.n
  | .reserve | .outer => liftY s.doY

/-- Pressure increment throughout layer; see `dY`. -/
def dp : Block → Ypk
  | .inner => liftY s.bore
  | .core => s.engine.p .core
  | .spin => s.engine.p .spin
  | .cap => liftY s.dop - uppY .cap s.cap.g
  | .reserve | .outer => liftY s.dop

/-- The release equations, with given changes in block moments.
The flux condition accounts for total changes in mass and axial flux;
cf. Paper II after (A12.1). -/
structure Released (row : Block → Mom) : Prop where
  dY : ∀ b, s.dY b = liftY s.doY - tailY b (fun c => (row c).n)
  dp : ∀ b, s.dp b = liftY s.bore + startY b (fun c => (row c).g)
  diY : s.diY = s.doY - totalY (fun c => (row c).n)
  dop : s.dop = s.bore + totalY (fun c => (row c).g)
  iF : s.iF = s.doF + ContinuationToEmission.current
    (totalY (fun c => (row c).n)) (totalY (fun c => (row c).j))

end Scene

/-- Admissibility of trial scenes, guaranteeing estimates to allow solving
the horizontal problem to populate all the strips of actual particles. -/
class SceneRule [Challenge] where
  test : Duo Scene → Prop

/-! ## Properties of admissible scenes -/

section

variable [Challenge] [AxisymmetricTransport] [Vacuum] [SceneRule]

namespace Scene

def yCost : Block → ℝ
  | .inner | .core | .spin => Real.exp (-0.3)
  | .cap | .reserve | .outer => Real.exp (-1e10)

def pCost : Block → ℝ
  | .inner | .core | .spin => Real.exp (-0.15)
  | .cap => Real.exp (2 * Ex.H)
  | .reserve | .outer => Real.exp (-1e10)

/-- Coarse estimates available while releasing — they need no release consistency. -/
structure Bounds (s : Duo Scene) : Prop where
  diY : Packet.Fits (fun w => (s w).diY) (Real.exp (-0.3))
  iF : Packet.Fits (fun w => (s w).iF) 1
  bore : Packet.Fits (fun w => (s w).bore) (Real.exp (-0.15))
  Xw : Packet.Fits (fun w => (s w).Xw) (Real.exp (-1e10))
  doY : Packet.Fits (fun w => (s w).doY) (Real.exp (-1e10))
  doF : Packet.Fits (fun w => (s w).doF) (Real.exp (-1e10))
  dop : Packet.Fits (fun w => (s w).dop) (Real.exp (-1e10))
  dY (b : Block) : Packet.Fits (fun w => (s w).dY b) (yCost b)
  dp (b : Block) : Packet.Fits (fun w => (s w).dp b) (pCost b)
  ipCorr : Packet.Fits (fun w => (s w).ipCorr) (Real.exp (-1e23))
  opCorr : Packet.Fits (fun w => (s w).opCorr) (Real.exp (-1e23))

end Scene

/-- Coarse estimates on admissible scenes. -/
class SceneLaw : Prop where
  bounds : ∀ {s}, SceneRule.test s → Scene.Bounds s

/-- Analyticity of fields computed from admissible scenes. -/
class SceneRigLaw : Prop where
  diY : RigOn (fun (s : Duo Scene) w => (s w).diY) {s | SceneRule.test s}
  iF : RigOn (fun (s : Duo Scene) w => (s w).iF) {s | SceneRule.test s}
  bore : RigOn (fun (s : Duo Scene) w => (s w).bore) {s | SceneRule.test s}
  doY : RigOn (fun (s : Duo Scene) w => (s w).doY) {s | SceneRule.test s}
  doF : RigOn (fun (s : Duo Scene) w => (s w).doF) {s | SceneRule.test s}
  dop : RigOn (fun (s : Duo Scene) w => (s w).dop) {s | SceneRule.test s}
  dY (b : Block) : RigOn (fun (s : Duo Scene) w => (s w).dY b) {s | SceneRule.test s}
  dp (b : Block) : RigOn (fun (s : Duo Scene) w => (s w).dp b) {s | SceneRule.test s}

end

/-- Engine has been run at an admissible input. -/
class SceneEngineLaw [Challenge] [Capacity] [SceneRule] [ElasticDrive.Playbook] : Prop where
  full : ∀ {s}, SceneRule.test s → ElasticDrive.Full (fun w => (s w).engine)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
