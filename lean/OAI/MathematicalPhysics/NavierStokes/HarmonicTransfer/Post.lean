module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlayBand
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReleaseEquationsAndTrialScenes


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

section

namespace Scene

variable [AxisymmetricTransport] [Vacuum] [Birth] (s : Scene) (b : Block) (i : Strip)

/-- Density injection (incoming grating). -/
def inject : Qpkt :=
  if b = .core ∧ i = .rc then born s.gr else 0

def Ybase : Qpkt :=
  AxisymmetricTransport.Y b i + liftQ (s.dY b)

def pbase : Qpkt :=
  AxisymmetricTransport.p b i + liftQ (s.dp b)

end Scene

variable [Challenge]

/-- Input to a horizontal strip solver. -/
abbrev Post := Duo Scene × Duo Scratch

namespace FastPack

fast_stage Post

end FastPack

abbrev laneRadius : ℝ := Real.exp 1e30

namespace Post

variable (p : Post)

abbrev scene := p.1
abbrev scratch := p.2

structure Okay [SceneRule] (t : Track) (p : Post) : Prop where
  scene : SceneRule.test p.scene
  scratch (w : World) : Scratch.Good w.width t (p.scratch w)

variable [AxisymmetricTransport] [Vacuum] [Birth] (b : Block) (i : Strip) (w : World)

def Y : PhysQ :=
  playQ ((p.scene w).Ybase b i) + (p.scratch w).Y

def pz : PhysQ :=
  playQ (gz ((p.scene w).pbase b i)) + TrigonometricField.dz (p.scratch w).p

def pa : PhysQ :=
  playQ (Packet.da ((p.scene w).pbase b i)) + Motion.da (p.scratch w).p

/-- Solve the horizontal equations forced by the scratch (here the
pressure enters as `pz, pa`: horizontal differential along the graph).
With track bounds, persistence of thin strips, and exact startup values.
Constraints on the gauge `w` include vanishing on a collar of strip
boundaries and at large axial coordinates. -/
structure Weld (l : Motion) : Prop where
  res : l.res (p.Y b i w) (p.pz b i w) (p.pa b i w) = (p.scratch w).force
  collar : ∀ x ∈ physQ.dom, x.2 ∈ qBand.rims → l.w x = 0
  sil_u : TrigonometricField.Silent (l.u - playQ (AxisymmetricTransport.u b i))
  sil_v : TrigonometricField.Silent l.v
  sil_w : TrigonometricField.Silent l.w
  sil_m : TrigonometricField.Silent
    (l.m - playQ (AxisymmetricTransport.m b i + (p.scene w).inject b i))
  u : TrackFit w.width (track b i) l.u laneRadius
  v : TrackFit w.width (track b i) l.v laneRadius
  w_fit : TrackFit w.width (track b i) l.w laneRadius
  m : TrackFit w.width (track b i) l.m laneRadius
  thin : awake b i = false → TrackFit w.width (track b i) l.m thinRadius
  far : ∀ x ∈ physQ.dom, scalePowerNorm 0.09 ≤ ‖Frame.z x‖ → l.w x = 0
  /-- Especially simple back frame in the detuned corridors. -/
  detuned : track b i ≠ .compact →
    l.w = 0 ∧ ‖2 * p.Y b i w - 1‖ ≤ Real.exp (-0.1) ∧
      ∃ z a : PhysQ, l.D z = -l.u ∧ l.D a = -l.v ∧
        ‖TrigonometricField.dz z‖ < 1 ∧ ‖TrigonometricField.dz a‖ <
          1 ∧ ‖Motion.da z‖ < 1 ∧ ‖Motion.da a‖ < 1 ∧
        TrigonometricField.Silent (z - playQ (AxisymmetricTransport.shift b i)) ∧
          TrigonometricField.Silent a

end Post

variable [AxisymmetricTransport] [Vacuum] [Birth] [SceneRule]

/-- Post domain on a strip: scene and scratch requirements. -/
def Post.box (b : Block) (i : Strip) : Set Post :=
  {p | p.Okay (track b i)}

/-- Basic specification for the horizontal solution. -/
structure Service (b : Block) (i : Strip) (f : Post → Duo Motion) : Prop where
  rig : RigOn f (Post.box b i)
  weld : ∀ p ∈ Post.box b i, ∀ w, p.Weld b i w (f p w)
  saddle (w : World) : Saddle w.width (track b i) ((fun p => f p w) '' Post.box b i)

/-- Assembly of all the strip solvers. -/
class Spool where
  solve : Block → Strip → Post → Duo Motion

class Spool.Law [Spool] : Prop where
  service (b i) : Service b i (Spool.solve b i)

end

/-!
## Moment return

We integrate a strip quantity in actual profile coordinates first,
then recover a packet. This is important in case of fat phases:
it is the *averaged* fields that enjoy macroscopic regularity.
-/

section

/-- Per-cell moments for a strip; integrate with positive measure. -/
def Motion.mom (l : Motion) (Y : PhysQ) : Mom :=
  (PhysQ.sumQ l.m, PhysQ.sumQ l.j, red (PhysQ.sumQ (l.g Y)))

variable [AxisymmetricTransport]

def AxisymmetricTransport.motion (b : Block) (i : Strip) : Motion :=
  ((playQ (AxisymmetricTransport.u b i), 0), 0, playQ (AxisymmetricTransport.m b i))

variable [Challenge]

def Post.returnMom (p : Post) (b : Block) (i : Strip) (w : World) (l : Motion) : Mom :=
  l.mom (p.Y b i w) - (AxisymmetricTransport.motion b i).mom (playQ (AxisymmetricTransport.Y b i))

namespace Spool

variable [Spool]

/-- Changes from bed to solved motion, for every world. -/
def returnMom (b : Block) (i : Strip) (p : Post) : Duo Mom :=
  fun w => p.returnMom b i w (Spool.solve b i p w)

/-- On the entire post box, returned moments have macro structure,
reality and startup silence, and depend with restricted regularity on the post. -/
class ReturnGood [SceneRule] : Prop where
  rig (b i) : RigOn (returnMom b i) (Post.box b i)
  good (b i) {p} (hp : p ∈ Post.box b i) (w : World) : Mom.Good w.width (returnMom b i p w)

end Spool

end

/-! ## Slow detuned -/

variable [Challenge]

class SlowSpool [AxisymmetricTransport] [Vacuum] [Birth] [SceneRule] : Prop where
  exists_solver (b i) : track b i = .slow → ∃ f, Service b i f

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
