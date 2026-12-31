module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorWheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aria
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchFoundry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fold

/-!
# Optical normalization and control: interfaces for AdS

The optical equation is `KL = 0` (see `Booth.kl`). This file
specifies:

* stationary solution (*chart*), solution after adding the tide
  (*actual*)
* linear optical solver for slow errors during launch (*echo*)
* some sharp properties comparing chart and actual – in
  particular, gap due to symmetry-breaking
* solver for soft optical errors during the iteration
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastInstances

open Set

namespace Tor

section
variable [Zoom]

/-- Separate rates for time, longitude and all other variables.
Used for τ, φ ≤ w. -/
structure Narrow (τ φ w : ℝ) (v : TS K) : Prop where
  t : High τ v.1
  lon : High φ (v.2.1 0)
  r : High w (v.2.1 1)
  lat : High w (v.2.1 2)
  p : High w v.2.2

def sweep (τ φ w : ℝ) (S : Set (TS K)) : Mesh (TS K) where
  s := S
  hood x := {y | Narrow τ φ w (y-x)}
  cost := w
  self x := by
    change Narrow τ φ w (x-x)
    rw [sub_self]
    exact ⟨.zero, .zero, .zero, .zero, .zero⟩

def thin (τ w : ℝ) (S : Set (K × K)) : Mesh (K × K) where
  s := S
  hood x := {y | High τ (y.1-x.1) ∧ High w (y.2-x.2)}
  cost := w
  self _ := ⟨by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩

/-- Invariance under a shift of time and longitude. -/
structure Fixed (b : Testament K) (t φ : K) : Prop where
  face (z : TS K) : b.face (z + TS.of t φ 0 0 0 0 0) = b.face z
  loft (z : TS K) : b.loft (z + TS.of t φ 0 0 0 0 0) = b.loft z
  freq (x : K × K) : b.freq (x + (t, 0)) = b.freq x

end

variable [Request] [Design] [Block]

/-- Compact-time rate for the nominal optical data. -/
abbrev longRate : ℝ := -(s 800 : ℝ) + s 350

/-- Compact-time rate in linear correction for launch. -/
abbrev echoRate : ℝ := -(s 470 : ℝ)

def slow (τ : ℝ) (S : Set (TS K)) : Mesh (TS K) :=
  sweep τ (s 271) Aurora.width S

def faceRate := (s 460 : ℝ)

/-- Regularity, rates, price and periods of optical fields at launch.
The raw (face and loft) fields give the generator and off-foot
quadratic via `rehom` and `clean`. Frequency has a coarser rate in
its scalar argument than we require of it on phase space, important
near the disk center. -/
structure Cargo (τ p : ℝ) (b : Booth K) (e : K)
    (F L : TS K → K) (f : K × K → K) : Prop where
  face : Stored p faceRate b.optPer F
  loft : Stored p faceRate b.optPer L
  freq : Stored p faceRate b.freqPer f
  face_slow : Fringe (slow τ univ).pad p F
  loft_slow : Fringe (slow τ univ).pad p L
  freq_slow : Fringe (thin τ (2 * Aurora.width) univ).pad p f
  phase : Fringe (slow τ (b.Far e)).pad p (fun z => f (z.1,z.c))

/-- Price for the difference between the actual and stationary
fields (size of the slow correction). -/
abbrev shiftPrice : ℝ := 2 * (s 800 : ℝ) - s 490

variable [Aria]

/-- Properties common to stationary and actual normalization. -/
structure Form (sky : KV 4 → KMat 4 4) (e l : K)
    (b : Testament K) (project : TS K → TS K) : Prop where
  booth : b.toBooth = { Aria.booth with freq := b.freq }
  cargo : Cargo longRate 0 b.toBooth e b.face b.loft b.freq
  screw (j : K) : IntK j → Fixed b (j * b.step / b.m) (j * b.yaw * K.pi)

  freq (x : K × K) : Price T.sVal (b.freq x - nu)
  yaw (x : K × K) : Price (s 295) (b.yawRate x)
  positive (x : K × K) : x.2 ∈ Icc (0.0575 + 0.0001 * e) 1 →
    l * b.scale ≤ b.yawRate x
  precession (x : K × K) : x.2 ∈ Icc 0.07 0.4 →
    Price (2 * T.sVal) (b.yawRate x - K.sqrt 3 / 27 * b.scale)
  twist (x : K × K) : x.2 ∈ Icc 0.07 0.4 →
    Price (2 * T.sVal + s 295)
      (-difZ b.yawRate x (0,1) - nu * (5/24) * b.scale^2)
  freq_open : Fringe (thin longRate Aurora.width {x | x.2 ∈ Icc 0.069 0.81}).pad 0 b.freq
  yaw_slow : Fringe (slow longRate (b.Far e)).pad (s 295) (fun z => b.yawRate (z.1,z.c))
  inverse : Fringe (slow longRate (b.Far e)).pad (-T.sVal) (fun z => (b.yawRate (z.1,z.c))⁻¹)

  equation : ∀ z ∈ b.Shore e, b.pkl sky b.A b.Q z = 0
  gradient : ∀ z ∈ b.Wide e, Price (T.sVal + s 295) (gradTS (b.A - b.initialA) z)
  quadratic : ∀ z ∈ b.Far e, Price (2 * (s 400 : ℝ) - s 272) (b.Q z - initialQ z)

  proj_reg : Fringe (slow longRate (b.Far (e+1))).pad 0 (fun z => project z - z)
  right_inv : ∀ z ∈ b.Far (e+1), project z ∈ b.Shore e ∧ (project z).castTo b.A = z
  left_inv : ∀ z ∈ b.Shore (e+2), z.castTo b.A ∈ b.Far (e+1) ∧ project (z.castTo b.A) = z

end Tor

section
variable [Request] [Design] [Block] [Aurora] [Aria] [Orb.Chart]

namespace Orb.Chart

/-- Stationary normalization. -/
class OK : Prop where
  form : Tor.Form Aurora.round (-4) 0.002 pact proj
  fixed (t φ : K) : Tor.Fixed pact t φ

end Orb.Chart

namespace Tor.Actual

variable [Actual]

/-- Normalization after adding the tide. -/
class OK : Prop where
  form : Form Aria.sky (-3) 0.001 pact proj
  face (z : TS K) : Price shiftPrice (pact.face z - Orb.Chart.pact.face z)
  loft (z : TS K) : Price shiftPrice (pact.loft z - Orb.Chart.pact.loft z)
  freq (x : K × K) : Price shiftPrice (pact.freq x - Orb.Chart.pact.freq x)
  prism : Prism pact.toBooth pact.A (-1) (pact.slack ^ 10)

end Tor.Actual

end

namespace Booth

section
variable [Zoom] (b : Booth K) (project : TS K → TS K)

/-- Crossing radius in BL coordinates relative to 3
(in spin units), read as a function of target coordinates.
Used at physical equator but defined more generally. -/
def reach (z : TS K) : K :=
  ((project z).2.1 1 + b.boost ((project z).2.1 2) - 3) / b.scale

/-- Its derivative along the torus flow. -/
def speed (z : TS K) : K :=
  difZ (b.reach project) z (b.orbit z)

/-- Part of the photon manifold. -/
def belt : Set (TS K) :=
  {z | z ∈ b.Far (-1) ∧ z.foot = z}

/-- Equatorial encounter. -/
structure CutAt (t c φ : K) (z : TS K) : Prop where
  belt : z ∈ b.belt
  time : z.1 = t
  label : z.c = c
  lon : (project z).2.1 0 = φ
  equator : (project z).2.1 2 = 0

end

end Booth

namespace Tor

section
variable [Zoom]

/-- Physical r needs to equal this function in order
to get target radius 3. -/
def reachFrom (A : TS K → K) (z : TS K) : K :=
  3 - (gradTS A z).2.2 1

def curve (t φ r y q : K) : TS K :=
  TS.of t φ r y (-1) 0 q

/-- Momentum (latitude component) derivative. -/
def dpy (f : TS K → K) (z : TS K) : K :=
  difZ f z (0,0,Pi.single 2 1)

/-- Sharp fold test at a mixed point (on a specified slice). -/
structure Bend (A : TS K → K) (scale : K) (z : TS K) : Prop where
  equator : (gradTS A z).2.2 2 = 0
  fall : z.2.2 2 * dpy (reachFrom A) z ≤ -scale / 300000 * (z.2.2 2)^2
  crit : z.2.2 2 = 0 → dpy (reachFrom A) z = 0
  concave : z.2.2 2 = 0 → dpy (dpy (reachFrom A)) z ≤ -scale / 3

def Bent (b : Testament K) : Prop :=
  ∀ t φ r q : K, curve t φ r 0 q ∈ b.Wide (-1) →
    Bend b.A b.scale (curve t φ r 0 q)

end

variable [Request] [Design] [Block]

abbrev hush : ℝ := 1.92 * (s 800 : ℝ)

/-- Sharp radius estimates at a point. -/
structure CloseAt (b : Booth K) (project : TS K → TS K) (z : TS K) : Prop where
  value : Price (s 292) (b.reach project z - z.c)
  time : Price hush (difZ (b.reach project) z TS.tick)
  lon : Price hush (difZ (b.reach project) z TS.Z)
  tan : z.c ∈ Icc 0.07 0.4 →
    ∀ v : TS K, Price 0 v → v.2.1 1 = 0 → v.2.2 1 = 0 →
      Price (s 292) (difZ (b.reach project - TS.c) z v)
  accel : z.c ∈ Icc 0.07 0.4 →
    Price (s 292) (difZ (b.speed project) z (b.orbit z))
  speed : z.c ∈ Icc 0.07 0.4 → (project z).2.1 2 = 0 →
    Price hush (b.speed project z)

def Close (b : Booth K) (project : TS K → TS K) : Prop :=
  ∀ z ∈ b.belt, CloseAt b project z

/-- Uniform upper bound for the splitting at equatorial encounters;
lower bound with a sign, for favorable time and longitude. -/
def Gap (b : Booth K) (project : TS K → TS K) : Prop :=
  ∃ a t₀ φ₀ : K, 0 < a ∧
    Price (2 * (s 800 : ℝ) + s 600 - s 500) a ∧
    Low (2 * (s 800 : ℝ) + s 600 + s 500) a ∧
    ∀ t c φ : K, c ∈ Icc 0.238 0.242 →
    ∀ z w : TS K, b.CutAt project t c φ z → b.CutAt project t c φ w →
      0 < z.2.2 2 → w.2.2 2 < 0 →
      |b.reach project z - b.reach project w| ≤ 0.9 * a ∧
      (|b.m * (t - t₀)| ≤ mon (s 350) → |φ - φ₀| ≤ 0.01 →
        b.reach project z < b.reach project w - 0.001 * a)

end Tor

namespace Orb
open Tor
variable [Request] [Design] [Block] [Chart] [Actual]

class Clip : Prop where
  bent : Bent Chart.pact
  old : Close Chart.pact.toBooth Chart.proj
  now : Close Actual.pact.toBooth Actual.proj
  gap : Gap Actual.pact.toBooth Actual.proj

end Orb

/-! ## Slow correction for launch -/

namespace Tor

section
variable [Zoom]

/-- KL variation in generator, off-foot quadratic and frequency,
for polar input. -/
def tweak (b : Testament K) (sky : KV 4 → KMat 4 4)
    (dA dQ : TS K → K) (df : K × K → K) (z : TS K) : K :=
  difZ (fun t : K =>
    let b' := { b.toBooth with freq := b.freq + t • df }
    b'.pkl sky (b.A + t • dA) (b.Q + t • dQ) z) 0 1

end

variable [Request] [Design] [Block]

/-- Exact linearized solver with an aperture change. -/
def Responds (b : Testament K) (sky : KV 4 → KMat 4 4) : Prop :=
  ∀ i j : K, -1 ≤ i → i < j → j ≤ 2 → Low 0 (j-i) →
  ∀ (p : ℝ) (R : TS K → K),
    Fringe (slow echoRate (b.Shore i)).pad p R →
    TilesOn b.trueOpt (b.Shore i) R →
    Lofted (b.Shore i) R →
    ∃ F L f,
      Cargo echoRate (p - s 470) b.toBooth j F L f ∧
      EqOn (tweak b sky (rehom F) (clean L) f) R (b.Shore j)

class Echo [Aria] [Actual] : Prop where
  responds : Responds Actual.pact Aria.sky

end Tor

/-! ## Soft correction during iteration -/

namespace Tor

variable [Zoom]

/-- Support for optical control: short speaker window
in a compact spatial region, repeated periodically. -/
def boothSet (b : Ticks K) (t₀ : K) : Set (KV 4) :=
  {x | AxK.srad x ∈ Icc (2*b.m) (4*b.m) ∧
    ∃ j : K, IntK j ∧ |x 0 - b.m * t₀ - j * b.period| ≤ 200 * b.m}

/-- Metric variation obeying price, rate, time period and support requirements.
Dummy spatial periods are not imposed here. -/
structure Control (b : Ticks K) (p r : ℝ) (g : KV 4 → KMat 4 4) (t₀ : K)
    (dg : KV 4 → KMat 4 4) : Prop where
  stored : Stored p r b.trueSpace dg
  symm (x : KV 4) : (dg x).IsSymm
  trace (x : KV 4) : ((g x)⁻¹ * dg x).trace = 0
  support (x : KV 4) : dg x ≠ 0 → x ∈ boothSet b t₀

/-- KL variation in metric, generator and off-foot quadratic. -/
def tune (b : Testament K) (g dg : KV 4 → KMat 4 4)
    (dA dQ : TS K → K) (z : TS K) : K :=
  difZ (fun t : K =>
    b.kl (g + t • dg) (b.A + t • dA) (b.Q + t • dQ) z) 0 1

/-- Linearized solver with output accuracy depending on the nominal
error and input price. The nominal metric need not be that of the
seed. Speaker time can be chosen freely (e.g. for a working fleet). -/
def Playable (b : Testament K) : Prop :=
  ∀ g fleet e, Ground b.toBooth g fleet e →
  ∀ k : ℝ, (∀ z ∈ b.Reel e, Price k (b.kl g b.A b.Q z)) →
  ∀ i j : K, e ≤ i → i < j → j ≤ 1 → Low 0 (j-i) →
  ∀ (r p : ℝ) (t₀ : K), r ∈ Icc σG (3*σG) →
  ∀ R : TS K → K,
    Fringe (Mesh.disc r (b.Reel i)).pad p R →
    TilesOn b.trueOpt (b.Reel i) R →
    Lofted (b.Reel i) R →
    ∃ dg F L,
      Control b.toTicks (p-1) r g t₀ dg ∧
      Stored (p-1) r b.optPer F ∧
      Stored (p-1) r b.optPer L ∧
      ∀ z ∈ b.Reel j, Price (p+k-2) (tune b g dg (rehom F) (clean L) z - R z)

structure Sound (b : Testament K) : Prop where
  prism (e : K) : e ∈ Icc (-1) 1 → Prism b.toBooth b.A e (b.slack ^ 6)
  playable : Playable b

def Plays (d : Stage) : Prop :=
  Sound d.seed.pact

end Tor

namespace Foundry

variable [Request] [Design] [Block] [Foundry]

class TorSea : Prop where
  established : Established model Tor.Plays

end Foundry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
