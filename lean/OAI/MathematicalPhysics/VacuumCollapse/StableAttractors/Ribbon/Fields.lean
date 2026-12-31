module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.TubeBasic

/-!
# Ribbon inputs and outputs

One tube, shortened at a super-polynomial depth. Frame components are in
an ordinary (unboosted) host-null frame ordered `e,A,n` with `e,n` pairing -1.

Incoming amplitudes in units of `d^m`; output fields `h,p,η` actual sizes
(rescaled metric change `h+p`, acceleration change `η`). `h` lives on
the phase circle (computed fields are periodic, mean zero). `p` is the
edge or mean.

Core estimates of ERibbon.5 and sharper O1 (EOpt). We use only data
circular to sufficient accuracy, making the sharpening intrinsic.
All bounds allow a fixed loss `R^C` (exponents written amply).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open ER

/-- Trace-free screen projection; the plus and cross components are
real and imaginary parts respectively. -/
def tt (h : Ten ℝ) : ℂ :=
  ⟨(h s(1, 1) - h s(2, 2)) / 2, h s(1, 2)⟩

/-- Row with an `e` slot. -/
def gauge (h : Ten ℝ) : X 4 := fun i => h s(0, i)

/-- Complement to the Lorenz components `(tt,gauge)`, recovered
by the principal gauge constraint symbol. -/
def defect (h : Ten ℝ) : X 4 :=
  fun i => if i = 0 then (h s(1, 1) + h s(2, 2)) / 2 else h s(3, i)

/-- Edge group (ee, middle, nn). -/
def band (ij : IdS) : ℕ := if ij = s(0, 0) then 0 else if ij = s(3, 3) then 2 else 1

/-- Incoming data for one tube. -/
structure Incoming where
  /-- Gauge row fundamental (take real part). -/
  a : X 3 → Four ℂ
  /-- TT positive harmonic. -/
  b : X 3 → ℂ
  /-- TT negative harmonic (must be smaller). -/
  minus : X 3 → ℂ

def ph (ψ : ℝ) : ℂ := Complex.exp (Complex.I * ψ)

def Incoming.tt (g : Incoming) (y : X 3) (ψ : ℝ) : ℂ :=
  ph ψ * g.b y + ph (-ψ) * g.minus y

def Incoming.gauge (g : Incoming) (y : X 3) (ψ : ℝ) : X 4 :=
  fun i => (ph ψ * g.a y i).re

structure Fields where
  h : X 4 × ℝ → Ten ℝ
  p : X 4 → Ten ℝ
  η : X 4 → Ten ℝ

/-- Total metric change, in tube coordinates at a given phase. -/
def Fields.q (Q : Fields) (x : X 4) (ψ : ℝ) : Ten ℝ :=
  Q.p x + Q.h (x, ψ)

instance : Sub Fields :=
  ⟨fun Q F => ⟨Q.h - F.h, Q.p - F.p, Q.η - F.η⟩⟩

/-- Express a covariant symmetric tensor in a frame of columns `f`. -/
def inFrame (f : Mat 4) (h : Ten ℝ) : Ten ℝ :=
  pack (Mat.pull (unpack h) f)

/-- Express frame components in the ambient basis. -/
def inBase (f : Mat 4) (h : Ten ℝ) : Ten ℝ :=
  inFrame f.inv h

namespace Tube
variable (g : Tube)

/-- Write a field given on the tube (in frame components) in ambient coordinates. -/
def push (h : TenF) (z : X 4) : Ten ℝ :=
  inBase (g.frm (g.back z)) (h (g.back z))

/-- Write an ambient field on the tube in frame components. -/
def pull (h : TenF) (x : X 4) : Ten ℝ :=
  inFrame (g.frm x) (h (g.emb x))

/-- Total metric change, ambient field after evaluation with a phase shift. -/
def wave (s : Span) (Q : Fields) (ψ : ℝ) : TenF :=
  g.push fun x => Q.q x (x 0 / s.lam + ψ)

/-- Targeting zero change (modulo η) of the normalized operator, at a phase shift. -/
def resid (s : Span) (Q : Fields) (ψ : ℝ) : TenF :=
  g.base.F (g.base.G + g.wave s Q ψ) - g.base.F g.base.G - g.push Q.η

end Tube

/-- Basic size factor: depth to a high power. -/
def Span.dt (s : Span) (t : ℝ) : ℝ := s.d t ^ s.m

namespace Test
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] (T : Test ι)

def inRad [Cur] (e : ℝ) (x : X 4) : ℝ :=
  T.s.ℓ ^ e * T.taper (x 0) * T.R ^ (10^8 : ℝ)

structure IncomingOK (p : ℋ E) (g : ℋ (E → Incoming)) : Prop where
  a : T.Bdry p (fun v => (g v).a) T.s.lo (T.inRad 1.5)
  b : T.Bdry p (fun v => (g v).b) T.s.lo (T.inRad 1.5)
  minus : T.Bdry p (fun v => (g v).minus) T.s.lo (T.inRad 2.5)

def hRad [Cur] (e : ℝ) (x : X 4) : ℝ :=
  T.s.dt (x 3) * T.s.ℓ ^ e * T.taper (x 0) * T.R ^ (10^30 : ℝ)

def pRad [Cur] (x : X 4) : ℝ :=
  T.s.dt (x 3) ^ (1.6 : ℝ) * T.s.ℓ * (T.taper (x 0))^2 * T.R ^ (10^30 : ℝ)

/-- Field estimates, with optional additional gain `z`. -/
structure Bounds (param : ℋ E) (Q : ℋ (E → Fields)) (z : ℋ ℝ := 1) : Prop where
  h : T.H param (fun v => (Q v).h) (fun x => z * T.hRad 1.5 x)
  defect_h : T.H param (fun v y => defect ((Q v).h y)) (fun x => z * T.hRad 2.5 x)
  nn_h : T.H param (fun v y => (Q v).h y s(3, 3)) (fun x => z * T.hRad 3.5 x)
  p (i) : T.Edg param (fun v y => (Q v).p y i)
    (fun x => z * T.pRad x / (T.s.W T.R x) ^ band i)
  η : T.Slow param (fun v => (Q v).η) (fun x => z * T.pRad x)

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
