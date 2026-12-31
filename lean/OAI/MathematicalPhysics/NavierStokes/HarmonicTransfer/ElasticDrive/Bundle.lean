module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Solve

/-!
# Unmasked update using active particles

This is the bundle solve needed for the full wake perturbation
(Paper II A10, A15). We fix the reference, about which the
perturbations must be tiny; the full solver here need not work
at large amplitudes.

We provide the solution in physical fields with one dummy variable,
so macro packets are recoverable wherever used. At the reference
it plays exactly the particle packets from the direct solver.

* `Admission`: `Drive.OK` suffices for both direct (masked if wide)
  and wake solvers. The direct solution stays nearby along such drives.
* `CastLaw`: properties of the bundle solver on these drives.
* `CastOpLaw`, `CastFullLaw`: the relation to the update on pairs,
  and the resulting full solution.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

namespace ElasticDrive

/-- Motion, radial acceleration, moments, raw pressure increment.
The last moment is itself pressure increment in reduced convention. -/
abbrev Bundle := Motion physQ × PhysQ × Mom × Ypk

abbrev Bundle.motion (x : Bundle) := x.1
abbrev Bundle.rr (x : Bundle) := x.2.1
abbrev Bundle.output (x : Bundle) := x.2.2.1
abbrev Bundle.raw (x : Bundle) := x.2.2.2

end ElasticDrive

namespace FastPack

fast_stage ElasticDrive.Bundle

end FastPack

namespace ElasticDrive

variable [Base] [GratingSpectrum] [Vacuum] [Reference]

namespace Drive

/-- Perturbation budget. -/
abbrev error : ℝ := Real.exp (-1e3)

open Packet

/-- Acceptable around the fixed reference. -/
structure OK (w : Width) (b : Bank) (d : Drive) : Prop where
  gr : Grating w d.gr
  gr_real : star d.gr = d.gr
  dY : Good w d.dY
  p : Good w d.p
  gr_close : WOver (d.gr - origin.gr) tWeight Set.univ (.const error)
  dY_close : WOver (d.dY - origin.dY b) tWeight Set.univ (.const error)
  p_close : WOver (d.p - origin.p b) tWeight Set.univ (.const error)

/- Physical macro fields for the bundle. -/

variable (d : Drive)

def Y (b : Bank) := playY (Base.Yref b + d.dY)
def Z := playY d.dY
def pz := playY (gz d.p)
def pa := playY (da d.p)

end Drive

namespace Bundle

open PhysQ TrigonometricField Compact

/-- Equations of the ideal particle bundle. -/
structure Physics (l : Motion physQ) (rr : PhysQ)
    (Y Z pz pa : PhysQ) : Prop where
  z : l.D l.u = -pz - rr * dz Z
  a : l.D (2 * Y * l.v) = -pa - rr * da Z
  rr_eq : rr = let inv := Ring.inverse (2 * Y)
               inv * l.D (l.D Z) - (inv * l.D Z)^2 - l.v^2
  cont : dt l.m + dz l.j + da (l.m * l.v) + PhysQ.dq (l.m * l.w) = 0
  drift : l.w = Packet.playQ damp *
    (l.u - Packet.playQ speed + Packet.playQ speed * Packet.playQ pitch * l.v)

open Packet (playY playQ red)

structure Trains (w : Width) (x : Bundle) : Prop where
  u : TrainBound w x.motion.u pWeight 1
  v : TrainBound w x.motion.v pWeight 1
  w_drift : TrainBound w x.motion.w pWeight 1
  m : TrainBound w x.motion.m pWeight 1
  rr : TrainBound w x.rr pWeight 1

structure Good (w : Width) (b : Bank) (d : Drive) (x : Bundle) : Prop where
  input : d.OK w b
  physics : Physics x.motion x.rr (fst (d.Y b)) (fst d.Z) (fst d.pz) (fst d.pa)
  real : star x.motion = x.motion
  trains : x.Trains w
  norm : ‖x‖ ≤ 1
  early_u (p) (hp : p ∈ physQ.dom) (he : Early (Frame.t p)) :
    x.motion.u p = playQ speed p
  early_v (p) (hp : p ∈ physQ.dom) (he : Early (Frame.t p)) : x.motion.v p = 0
  early_w (p) (hp : p ∈ physQ.dom) (he : Early (Frame.t p)) : x.motion.w p = 0
  output : x.output.Good w
  raw : Packet.Good w x.raw
  n : playY x.output.n = qBand.total (x.motion.m - playQ (Base.m b))
  j : playY x.output.j = qBand.total (x.motion.j - playQ (Base.m b * speed))
  raw_eq : playY x.raw = -qBand.total (x.motion.m * x.rr)
  g : x.output.g = red x.raw

structure Match (x x' : Bundle) : Prop where
  u : Wake.Agrees x.motion.u x'.motion.u
  v : Wake.Agrees x.motion.v x'.motion.v
  w : Wake.Agrees x.motion.w x'.motion.w
  m : Wake.Agrees x.motion.m x'.motion.m
  raw : Packet.Agree (Column front) x.raw x'.raw
  output : x.output.Match front x'.output

end Bundle

open Packet Ride

/-- Playing a single bank of the direct solver. -/
def playBundle (b : Bank) (x : Kit Qpkt) (r : Run Qpkt) : Bundle :=
  (((playQ (x.u r), playQ (x.v r)), playQ (x.w r), playQ (x.m r)),
    playQ (x.rr r),
    report b (x.m r) (x.u r) (x.rr r),
    -intQ (x.m r * x.rr r))

/-! ## Solving

We express the solution explicitly using the wake solver.
First we check admission and compatibility with the direct solve
(`Patch`). Then we show that the reports are correct macros
(`Reply`) and implement the update on pairs (`CastOp`).
-/

namespace Casting
open PhysQ (sumQ)

def m₀ (b : Bank) := playQ (Base.m b)
def j₀ (b : Bank) := playQ (Base.m b * Compact.speed)

variable (b : Bank) (x : Kit PhysQ) (y : Run PhysQ)

def n := x.m y - m₀ b
def j := x.m y * x.u y - j₀ b
def push := -(x.m y * x.rr y)

def raw := sumQ (push x y)

def reply : Mom := (sumQ (n b x y), sumQ (j b x y), red (raw x y))

def finish : Bundle := (Wake.motion x y, x.rr y, reply b x y, raw x y)

end Casting

def Drive.wakeKit (d : Drive) (b : Bank) := Kit.play (d.kit b)

variable [Solver]

def wakeRef (b : Bank) : Wake.Reference :=
  ⟨origin.kit b, origin.run false b⟩

variable [Wake.Factory]

def Drive.wakeRun (d : Drive) (b : Bank) :=
  Wake.run (wakeRef b) (d.wakeKit b)

/-- Solve in physical fields, reporting the moments as recovered packets. -/
def bundle (b : Bank) (d : Drive) : Bundle :=
  Casting.finish b (d.wakeKit b) (d.wakeRun b)

variable [Challenge]

/-- Direct run in physical fields (comparison solution). -/
def leg (μ : Bool) (b : Bank) (d : Drive) :=
  Run.play (solve μ (d.kit b))

class Admission : Prop where
  ref (b : Bank) : (wakeRef b).Good
  ok (w b) : (origin.drive b).OK w b
  equipped {w b d} (h : Drive.OK w b d) (μ) : d.Equipped μ w
  near {w b d} (h : Drive.OK w b d) : Wake.Near w (wakeRef b) (d.wakeKit b)
  change {w b d} (h : Drive.OK w b d) {μ} (hm : Direct μ w) :
    ‖leg μ b d - leg μ b (origin.drive b)‖ ≤ Real.exp (-100)

/-- Bundle solution: admissibility, compatibility with direct solutions (unmasked: exact;
masked: agreement through the interaction region), and compatibility within the wake
family. -/
class CastLaw : Prop where
  -- Narrow drive: solve all the way through by compact symbols.
  eq_play {b : Bank} {d : Drive} (hd : d.OK .narrow b) :
    bundle b d = playBundle b (d.kit b) (Ride.solve false (d.kit b))
  mixed (w : World) {d d' : Drive} {b : Bank}
    (hd : d.OK w.width b) (hd' : d'.Equipped true w.width)
    (hg : d.gr = d'.gr) (hy : Agree (Column front) d.dY d'.dY)
    (hp : Agree (Column front) d.p d'.p) :
    (bundle b d).output.Match front
      (playBundle b (d'.kit b) (Ride.solve true (d'.kit b))).output
  good (w : World) {b : Bank} {d : Drive} (hd : d.OK w.width b) :
    Bundle.Good w.width b d (bundle b d)
  early_m (w : World) {b : Bank} {d : Drive} (hd : d.OK w.width b)
      (p) (hp : p ∈ physQ.dom) (he : Early (Frame.t p)) :
    (bundle b d).motion.m p = playQ (Base.m b + d.injection b) p
  rig (w : World) (b : Bank) :
    RigOn (bundle b) {d | d.OK w.width b}
  front (w : World) {b : Bank} {d d' : Drive}
      (hd : d.OK w.width b) (hd' : d'.OK w.width b)
      (hg : d.gr = d'.gr) (hy : Agree (Column HarmonicTransfer.front) d.dY d'.dY)
      (hp : Agree (Column HarmonicTransfer.front) d.p d'.p) :
    (bundle b d).Match (bundle b d')

theorem CastLaw.seed [Admission] [CastLaw] (b : Bank) :
    bundle b (origin.drive b) = playBundle b (origin.kit b) (origin.run false b) :=
  CastLaw.eq_play (Admission.ok _ b)

/-! ## The update and final solution -/

def State.active (s : State) (b : Bank) := bundle b (s.drive b)

class CastOpLaw [ElasticOp] [FullOp] : Prop where
  step (i r w b) : FullOp.step i r w b = ((form i r w).active b).output
  drive_ok {i r} (hi : i ∈ nearbyInput) (hr : r ∈ nearbyRows) (w b) :
    ((form i r w).drive b).OK w.width b

/-- After solving the implicit-function equation we have a full solution
in both worlds, in particular the resulting active bundles obey physics
and reproduce the moments. -/
class CastFullLaw [Capacity] [Playbook] : Prop where
  good {s} (hs : Full s) (w b) : Bundle.Good w.width b ((s w).drive b) ((s w).active b)
  output {s} (hs : Full s) (w b) : ((s w).active b).output = (s w).rows b
  diff {s} (hs : Full s) (b) : ‖duoDiff (fun w => (s w).active b)‖ ≤ 1

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
