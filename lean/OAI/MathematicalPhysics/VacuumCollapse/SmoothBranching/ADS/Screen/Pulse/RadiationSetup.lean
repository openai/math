module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SoloTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Force
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationTail

/-!
# The high pulse problem

At fixed screen solver settings (the `Radio`) we will take a small step of
approximate solution on high packets. See ADS qpre, in particular weights
and the radiation and station problems.

Here we define the class of packets (`Boxed`) as well as their source size
and approximate compatibility. These are on the whole screen-to-wall shell.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo WGeo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-! ## Whole packets -/

/-- Support window in inner time, for use near the screen. -/
def flash (S : Stage) (T : BandSpec) (u : K) : Prop :=
  ∃ j : K, IntK j ∧ Price (-T.β) (T.N * (ftn*u - S.G.vertex - K.pi*j))

structure Flick {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (S : Stage) (T : BandSpec) (f : K → A) : Prop where
  band : TimeBand T.lower (T.l - life) (T.h - life) f
  support (u : K) (hu : ¬flash S T u) : f u = 0

structure CompactF {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] (S : Stage) (T : BandSpec) (f : KV 4 → A) : Prop where
  wide : Kiosk.WideF Kiosk.cycle S.w f
  yaw : Kiosk.YawF S.P.p f
  flick (y) (hy : ktx 0 y ∈ Kin.cabin) : Flick S T (fun u => f (ktx u y))

structure CompactK (S : Stage) (T : BandSpec) (a : Kin.Dials) : Prop where
  wide : Kiosk.WideK Kiosk.cycle S.w a
  yaw : Kiosk.YawK S.P.p a
  flick (n) : Flick S T (fun u => Kin.readK a (u,n))

/-- For a source or field, one whole packet with symmetries. -/
structure Boxed (S : Stage) (T : BandSpec) (f : Kin.Burden) : Prop where
  parcel : Parcel S T f.1
  compact : CompactK S T f.2
  neat : Kin.NeatB ftn f

/-- From cabin to lab, compact tensor (not density). Used with short support. -/
def unroll (Q : KMat 3 3) (f : Inn) : LabTen :=
  fun _ x =>
    if AxK.srad x ≤ 2 * ftn then
      let C := (Kin.cabinMat Q)⁻¹
      kZ x ^ 2 • (Cᵀ * f (Kin.toCabin ftn Q x) * C)
    else 0

/-! ## Weights -/

namespace BandSpec

/-- Radial distance in short units. -/
def sx (T : BandSpec) (x : KV 4) : K := T.N * rhoDisk x

/-- Multiply a density by this to measure its size as a high-packet source. -/
def weight (T : BandSpec) (x : KV 4) : K :=
  rhoDisk x ^ 2 * (kZ x + T.N⁻¹) ^ 2 / T.N

/-- Loss allowed in compact divergence. -/
def fee (T : BandSpec) (x : KV 4) : K :=
  (1 + (T.sx x)⁻¹) * (1 + T.N * kZ x)

def widen (T : BandSpec) (j' β' : ℝ) : BandSpec := { T with j := j', β := β' }

end BandSpec

/-- Crudest price on the whole shell. -/
structure Weak (v : ℝ) (f : Kin.Burden) : Prop where
  bulk (θ x) (hx : x ∈ shell gate 1) : Price v (f.1 θ x)
  screen : Kiosk.CostK v f.2

structure SizeOn (T : BandSpec) (v : ℝ) (f : Kin.Burden) (U : Set (KV 4)) : Prop where
  bulk (θ x) (hx : x ∈ U) : Price v (T.weight x • f.1 θ x)
  screen : Kiosk.CostK v (T.N⁻¹ • f.2)

/-- Size as a source at packet settings T. -/
abbrev Size (T : BandSpec) (v : ℝ) (f : Kin.Burden) := SizeOn T v f (shell gate 1)

/-! ## Radio -/

/-- Screen solver settings with choice of phase fronts. -/
structure Radio where
  q : Pilot
  k : ℝ
  P : Plan
  σ : Speed
  p : WallTen
  marks : Marks
  χ : Signal
  G : Glass

namespace Radio

variable [Tidy] [Solo] (R : Radio)

def reg : LabTen := regular R.P.s R.σ R.p
def Q : KMat 3 3 := getQ (centerConn R.reg)
def stage : Stage := ⟨R.P, R.Q, R.q.width, R.σ.ν, R.G⟩

structure OK : Prop where
  enabled : Enabled R.q R.k R.P R.σ R.p (some R.marks) R.χ
  ceiling : R.k ≤ c 130
  present : R.P.g.u 0 ≠ 0
  primary : R.P.g.q 0 = 0
  era : Era R.P R.σ.ν R.reg R.G

def act : Act := Solo.solo R.q R.P.s R.σ R.p (some R.marks) R.χ
def state : Kin.Burden := R.act.sound
def g : LabTen := R.state.1
def baton : Baton := Solo.lead R.q R.P.s R.σ R.p
def panel : Kiosk.Panel := Screen.panel R.q (some R.marks)
def station : Kin.Pair := Kiosk.here R.Q R.state

def Fits (h : Kin.Burden) : Prop :=
  Kin.dFits R.q R.station (Kiosk.here R.Q h)

def Tangent (h : Kin.Burden) : Prop :=
  Kiosk.Tangent R.panel R.σ R.Q R.state h

/-- Bare linearized residual (without control terms). -/
def bare (h : Kin.Burden) : Kin.Burden :=
  Kin.dClean R.q R.σ.ν ftn R.Q R.g R.state.2 h.1 h.2

def op [Kiosk.Feedback] (h : Kin.Burden) : Kin.Burden :=
  Kiosk.dLoad R.panel R.σ R.Q R.state R.χ h

/-- Quality of compatibility with the station and bulk constraints. -/
structure Compat (T : BandSpec) (v : ℝ) (f : Kin.Burden) : Prop where
  div (θ x) (hx : x ∈ shell gate 1) :
    Price v ((T.weight x / T.fee x) • divB R.σ.ν R.g f.1 θ x)
  time (u) : Price v (Kin.timeCharge R.station (Kin.innerB ftn R.Q f) u / T.N)
  axis (u) : Price v (Kin.axisCharge R.station (Kin.innerB ftn R.Q f) u / T.N)

end Radio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
