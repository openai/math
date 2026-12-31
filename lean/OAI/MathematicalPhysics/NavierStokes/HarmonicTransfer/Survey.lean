module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageRelease
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.State


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

/-! ## Release accessors -/

/-- The physical fields' total, recovered as a packet. -/
def Micro.total (a : physS.FVol) : Skt := deckS.recover (totalF a)

namespace Source

variable [Capacity] [Challenge] [Release]

def scene (x : Source) := Release.solve x

abbrev s (x : Source) (w : World) := x.scene w

abbrev sent (x : Source) := x.post x.scene

/-- Strip motion for this scene. -/
def l [Spool] (x : Source) (w : World) (b : Block) (i : Strip) : Motion :=
  Spool.solve b i (x.sent b i) w

section

variable [AxisymmetricTransport] [Vacuum] (x : Source) (w : World) (b : Block) (i : Strip)

/-- Area and pressure derivatives without scratches. -/
def Y0 : PhysQ := playQ ((x.s w).Ybase b i)

def pz0 : PhysQ := playQ (gz ((x.s w).pbase b i))

def pa0 : PhysQ := playQ (da ((x.s w).pbase b i))

/-- Area as seen by the strip solver. -/
abbrev Y : PhysQ := (x.sent b i).Y b i w

abbrev pz : PhysQ := (x.sent b i).pz b i w

abbrev pa : PhysQ := (x.sent b i).pa b i w

end

variable [AxisymmetricTransport] [Vacuum] [Spool] [SceneRule] [ElasticDrive.Playbook]
  [Release.Law] {x : Source}

lemma Good.result (hx : x.Good) : x.Result x.scene := Release.Law.result hx

lemma Good.sent (hx : x.Good) (b i) : x.sent b i ∈ Post.box b i :=
  ⟨hx.result.test, fun w => hx.marks w b i⟩

lemma rig_scene : RigOn scene {x | Good x} := Release.Law.rig

lemma rig_sent (b i) : RigOn (fun x : Source => x.sent b i) {x | Good x} := by
  refine rig_scene.prodMk ?_
  fun_prop

variable [Birth] [Spool.Law]

lemma Good.weld (hx : x.Good) (w b i) : (x.sent b i).Weld b i w (x.l w b i) :=
  (Spool.Law.service b i).weld _ (hx.sent b i) _

lemma rig_l (w b i) : RigOn (fun x : Source => x.l w b i) {x | Good x} :=
  ((Spool.Law.service b i).rig.comp (rig_sent b i) (fun _ hx => hx.sent b i)).apply _

end Source

/-! ## Comparison theorem: statement -/

namespace Micro

/-- Track estimates at every strip. -/
def Trim (w : Width) (f : physS.FVol) (k : ℝ) : Prop :=
  ∀ b i, TrackFit w (track b i) (f b i) k

/-- Comfortable range of error sizes for comparison estimates. -/
structure Range (k : ℝ) : Prop where
  lower : Real.exp (-1.8e33) ≤ k
  upper : k ≤ 1

abbrev cost : ℝ := Real.exp 1e30

end Micro

open Micro

namespace Scene

variable [AxisymmetricTransport] [Vacuum] (s : Scene)

/-- Inner height correction. -/
def dy (m : physS.FVol) : Skt :=
  s.oY - total m - (AxisymmetricTransport.iY + s.diY)

/-- Inner current correction. -/
def df (m j : physS.FVol) : Skt :=
  s.oF + ContinuationToEmission.current (total m) (total j) - (AxisymmetricTransport.iF + s.iF)

/-- Total pressure-increment correction. -/
def jump (g : physS.FVol) : Skt :=
  AxisymmetricTransport.ip + s.bore + red (total g) - (AxisymmetricTransport.op + s.dop)

end Scene

namespace Source

variable [Capacity] [Challenge] [Release] [Spool]
variable (x : Source) (w : World)

/-- Density and current at release. -/
abbrev m : physS.FVol := fun b i => (x.l w b i).m

def j : physS.FVol := fun b i => (x.l w b i).j

variable [AxisymmetricTransport] [Vacuum]

/-- Pressure-increment density (raw) at release. -/
def g : physS.FVol := fun b i => (x.l w b i).g (x.Y w b i)

structure Comparison (k : ℝ) : Prop where
  dy {a} (ha : Trim w.width (a - x.m w) k) :
    Pale w.width ((x.s w).dy a) (cost * k)
  df {a b} (ha : Trim w.width (a - x.m w) k) (hb : Trim w.width (b - x.j w) k) :
    Pale w.width ((x.s w).df a b) (cost * k)
  jump {a} (ha : Trim w.width (a - x.g w) k) :
    Pale w.width ((x.s w).jump a) (cost * k)
  Y {a} (ha : Trim w.width (a - x.m w) k) :
    Trim w.width (ContinuationToEmission.area (x.s w).oY a - x.Y0 w) (cost * k)
  pz {a} (ha : Trim w.width (a - x.g w) k) :
    Trim w.width (fun b i =>
      liftF (playS (gz (AxisymmetricTransport.ip + (x.s w).bore))) b i +
        TrigonometricField.dz (mountF a b i) -
      x.pz0 w b i) (cost * k)
  pa {a} (ha : Trim w.width (a - x.g w) k) :
    Trim w.width (fun b i =>
      liftF (playS (da (AxisymmetricTransport.ip + (x.s w).bore))) b i + Motion.da (mountF a b i) -
      x.pa0 w b i) (cost * k)

end Source

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
