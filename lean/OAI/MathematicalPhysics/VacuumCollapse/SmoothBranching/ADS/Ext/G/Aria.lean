module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAurora
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoVoice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorch

/-!
# Calibrated body geometry on the block

AdS construction. Here we put together:

* `Aria.Sound`: the metric in the photon band (including
  continuation below the seat), and signature of the tide there.
* `Aria.OK`: the compactified metric and its relation to the above,
  and the chart for all the launching work. Includes the bridge
  for slow angular and temporal moves in the compact region.

Here the chart is *after* calibration. As before all times increase
towards the future. Simply transforming the central core metric
now gives the compactified metric used as the model metric on the
block. This will also pin down the geometry up to flat errors in the
real construction.

The booth data include clocks and wall pulse prescriptions (not
yet the frequency field – for that we need the output of toric
normalization).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Weave
open scoped Matrix

variable [Request] [Design] [Block]

class Aria where
  chart : Weave
  /-- The booth *except* frequency (which is not used at this step). -/
  booth : Booth K
  /-- In round polar coordinates. -/
  sky : KV 4 → KMat 4 4
  /-- Horizontal vector specifying the leading symmetry-breaking tide.
  Macro time argument. -/
  tone : K → KV 3

namespace Aria

/-! ## Sounding the photon band -/

def skyDisc (x : KV 4) : Set (KV 4) :=
  {y | High (c 190) (size * (y 0 - x 0)) ∧ High (s 260) (y 1 - x 1) ∧
    High Aurora.width (y 2 - x 2) ∧ High Aurora.width (y 3 - x 3)}

variable [Aurora] [Aria]

def zone : Set (KV 4) := Aurora.port ⁻¹' Aurora.yard

def tide (x : KV 4) : KMat 4 4 :=
  (size^2)⁻¹ • (sky x - Aurora.round x)

def minus (x : KV 4) : KMat 4 4 :=
  (2:K)⁻¹ • (tide x - tide (shiftZ K.pi x))

def note : ℝ := (s 600 : ℝ) - c 170

def quiet : ℝ := (s 600 : ℝ) + s 240

/-- Angular signal `Y(n)` of the electric mode. -/
def signal (t : K) (n : KV 3) : K :=
  n 2 * (tone t ⬝ᵥ n)

/-- `9Y + Y''` on great-circle data. -/
def forcing (t : K) (n n' : KV 3) : K :=
  7 * signal t n + 2 * signal t n'

/-- A Schwarzschild photon tangent, in polar coordinates:
at r=3, normalized to time √27, spatial Cartesian part 3n',
where n' is unit and tangent to the sphere. -/
def Photon (x v : KV 4) (n n' : KV 3) : Prop :=
  n = unit (x 1) (x 3) ∧ n ⬝ᵥ n' = 0 ∧ n' ⬝ᵥ n' = 1 ∧
  polarJac (vec4 (x 0) (x 1) 3 (x 3)) *ᵥ v =
    ktx (K.sqrt 27) ((3:K) • n')

/-- Second-form signal on a photon tangent. -/
def second (x v : KV 4) : K :=
  v ⬝ᵥ (difZ minus x (vec4 0 0 1 0) *ᵥ v)

def loud (t : K) : K := K.sqrt (tone t ⬝ᵥ tone t)

class Sound : Prop where
  ticks : booth.Good
  tiny : booth.Tiny
  m_eq : booth.m = size
  scale_eq : booth.scale = T.sZ
  gap_eq : booth.gap = Aurora.gap
  slack_eq : booth.slack = mon 10
  frugal : booth.Frugal (-(s 885 : ℝ))
  boost : Stored 0 Aurora.width dummy booth.boost
  boost_eq (y : K) : |y| ≤ 2 → booth.boost y = Aurora.boost y

  lift : LiftsOn sky zone
  hol : ∀ x ∈ zone, Hol sky (skyDisc x)
  symm : ∀ x ∈ zone, (sky x).IsSymm
  periodic : ∀ x ∈ zone, ∀ j, IntK j → sky (shiftZ (j * 2 * K.pi) x) = sky x
  screw : ∀ x ∈ zone, ∀ j, IntK j →
    sky (shiftZ (j * booth.yaw * K.pi) (shiftT (j * booth.step / booth.m) x)) = sky x
  antipode : ∀ x ∈ zone,
    sky (shiftZ K.pi (Aurora.revY *ᵥ x)) = Aurora.revY * sky x * Aurora.revY
  bound : ∀ x ∈ zone, Price 0 (tide x)

  horizontal (t : K) : tone t 2 = 0
  regular : RegularZ (c 190) tone Set.univ
  price (t : K) : Price note (tone t)
  nonzero : ∃ t, mon ((s 600 : ℝ) + c 171) ≤ loud t
  peak : ∃ t, ∀ u, loud u ≤ 2 * loud t

  value : ∀ x ∈ zone, Price quiet (minus x)
  radial : ∀ x ∈ zone, Price note (difZ minus x (vec4 0 0 1 0))
  tangent : ∀ x ∈ zone, ∀ v, Price 0 v → v 2 = 0 → Price quiet (difZ minus x v)
  electric : ∃ η : K, 0.01 < η ∧ η < 1000 ∧
    ∀ x ∈ zone, ∀ v n n', Photon x v n n' →
      Price quiet (second x v - η * forcing (size * x 0) n n')

/-! ## Compactified metric -/

open Wave Wave.Pr Screen Launch

variable [Loom] [Dress] [Beacon] [Lens]

def g : KV 4 → KMat 4 4 :=
  chart.weft (central Dress.z₀)

def realm : Set (KV 4) := booth.Dom (-1)

def pocket : Set (KV 4) := {x ∈ realm | r x ≤ 4}

def motion : Set (K × K × KV 3) :=
  {a | High ((s 800 : ℝ) - s 470) a.1 ∧ High (s 260) a.2.1 ∧ High Aurora.width a.2.2}

/-- Moves in the compact region, as needed for toric correction. -/
def Slow {α : Type} [Arcs α] (f : KV 4 → α) : Prop :=
  ∀ x ∈ pocket, Hol (fun a => f (Voice.path x a)) motion

class OK : Prop where
  yaw : booth.yaw = chart.yaw
  lam : booth.lam = chart.lam
  rate : booth.rate = chart.rate
  spin : booth.spin = chart.spin
  period : booth.period = chart.period
  beats : booth.beats = Dress.D
  start : booth.start = chart.lam * (K.pi/2)
  pitch : booth.pitch = chart.lam * mon ((s 800 : ℝ) - s 470)
  halo : booth.halo = mon (s 875)

  agrees : ∀ x ∈ zone, size • polar x ∈ realm →
    sky x = (polarJac x)ᵀ * g (size • polar x) * polarJac x

  maps : Set.MapsTo chart.pull realm (Lab.shell (edge 7) (1 + mon (s 866)))
  through : ∀ x ∈ realm, srad x ≤ K.pi/2 → chart.pull x ∈ Lab.shell (edge 7) 1
  wall : ∀ x ∈ realm, 0.4 ≤ srad x → chart.wall (chart.pull x) = x
  away : ∀ x ∈ realm, 0.01 ≤ z x →
    0.001 ≤ kZ (chart.pull x) ∧ srad (chart.pull x) ≤ 0.999

  pull_reg : RegularZ (s 880) chart.pull realm
  push_reg : RegularZ (s 880) chart.push (chart.pull '' realm)
  ratio_reg : RegularZ (s 880) chart.ratio realm
  inverse : ∀ x ∈ realm, ∀ y ∈ disc (s 880) x, chart.push (chart.pull y) = y
  antipode : ∀ x ∈ realm, chart.pull (parity x) = parity (chart.pull x)
  deck : ∀ x ∈ realm, ∀ j, IntK j →
    chart.pull (shiftT (j * booth.period) x) = shiftT (j * loop) (chart.pull x)

  pull_jac : ∀ x ∈ realm, Price 0 (Cal.Jac chart.pull x)
  push_jac : ∀ x ∈ realm, Price 0 (Cal.Jac chart.push (chart.pull x))
  conformal : ∀ x ∈ realm, omega x = chart.ratio x * kZ (chart.pull x)
  unit : ∀ x ∈ realm, chart.ratio x ∈ Set.Icc 0.99 1.01

  to_bowl : Set.MapsTo chart.pull pocket Launch.bowl
  ratio_slow : Slow chart.ratio
  jac_slow : Slow (Cal.Jac chart.pull)
  motion_lift : ∀ x ∈ pocket,
    ∃ a, Set.MapsTo a motion poseSet ∧ Hol a motion ∧
      ∀ d ∈ motion, chart.pull (Voice.path x d) = pose (chart.pull x) (a d)

  label : ∀ x ∈ realm, 1 ≤ srad x →
    booth.wall x = chart.lam * (K.pi/2 - Lens.cut (KSph.toSph (booth.yWall x)))
  T : ∀ x ∈ realm, booth.T x = Cal.Jac chart.push (chart.pull x) *ᵥ dt

end Aria

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
