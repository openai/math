module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Short cap course

We start the relay on caps in north/south pairs at the four mouths,
with three slots per cap (ADS rgeo). See also ADS dann for the related
pocket geometry on a much finer scale.

Here we specify the slot trajectory and the corner targets. Work in
the northern picture also for the southern slots, via reversal.
The corner targets use a *static* geometry (Ann's pilot) and static
pitch; when encountered in the varying relay, the positions are
perturbed slightly. The targets at the eastern mouth are important
for aiming a long strand through cap corners.

We need these prescriptions not only on the symbolic side but as
data of the raw renderer. So we give them over either field, by
parameterizing over the needed operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open DSL Ultra ZoomCalc Geod T.Glide
open scoped Matrix

/-- Mouth after possible reversal. -/
inductive Gate | east | west
deriving DecidableEq, Inhabited

/-- The three slots, ordered by increasing Y in pocket coordinates. -/
inductive Band | left | mid | right
deriving DecidableEq, Inhabited

/-- Slot (one wing on one cell). -/
@[ext] structure Seat where
  gate : Gate
  south : Bool
  band : Band
deriving DecidableEq, Inhabited

/-- Geometry independent of the year. -/
structure Stone (A : Type) where
  b : Ann A
  /-- Angular scale (length in pocket coordinates). Cap depth scale
  in the same coordinates is L². -/
  L : A
  /-- Baseline pitch unit. -/
  yaw : A
  /-- Curvature we use in the launch phase. -/
  H : A

/-- Operations needed over either field. -/
structure Kit (A : Type) where
  pi : A
  turnOn : A → A
  /-- Jacobian of a pocket chart. -/
  jac : (Vec4 A → Vec4 A) → Background A
  /-- Positions by null shots. -/
  run : Guide A → Coord A → Vec4 A

/-- A spacetime point in a cap represented in pocket coordinates. -/
structure Site (A : Type) where
  gate : Gate
  south : Bool
  u : Vec4 A

section
variable {A : Type} [Field A]

namespace Kit
variable (k : Kit A)

def rise (a b x : A) : A :=
  k.turnOn ((x-a) / (b-a))

def band (m n x : A) : A :=
  k.rise n m x * k.rise n m (-x)

end Kit

/-- Cartesian reversal on the southern seats. -/
def turn (south : Bool) (u : Vec4 A) : Vec4 A :=
  if south then ![-u 0, u 1, -u 2, -u 3] else u

/-- z-coordinate at launch. -/
def Band.bar : Band → A
  | .left => -(1/2)
  | .mid => 0
  | .right => 1/2

namespace Stone
variable (m : Stone A) (k : Kit A)

/-- Pocket chart to Cartesian, reversed if needed. -/
def chart (south : Bool) (u : Vec4 A) : Vec4 A :=
  turn south (m.b.chart (m.b.pocket u))

/-- y-center of cap (i.e. middle launch latitude). -/
def center : Gate → A
  | .east => m.b.a * m.b.offR
  | .west => m.b.a * (k.pi - m.b.offL)

/-- Spacetime position of site. -/
def point (s : Site A) : Vec4 A := m.chart s.south s.u

/-- Normalized depth. -/
def v (s : Site A) : A := s.u 2 / m.L^2

/-- Normalized latitude. -/
def z (s : Site A) : A := (s.u 3 - m.center k s.gate) / m.L

variable (i : Seat)

/-! ### Launch

The restricted covector is fixed by aiming for tangency in a
static reference at depth zero. We add a linear correction in the
launch depth variable, to control chirp torque.
-/

/-- Compress the depth label outside the working range. -/
def crop (r s : A) (l : Launch A) : Launch A :=
  Function.update l 2 (k.band r s (l 2 / m.L^2) * l 2)

/-- Put in the launch latitude. In the working range, labels are exactly the pocket
coordinates T, Z, x (not normalized). -/
def embed (l : Launch A) : Vec4 A :=
  pack (m.crop k 115 120 l) (m.center k i.gate + i.band.bar * m.L)

/-- Launch point. -/
def q (l : Launch A) : Vec4 A := m.chart i.south (m.embed k i l)

/-- Reference metric, in the *northern* chart; normalized pocket units. -/
def base : Mat4 A :=
  let u := m.embed k i 0
  let J := k.jac (m.chart false) u
  (m.b.pocketUnit^2)⁻¹ • (Jᵀ * m.b.gCart (m.chart false u) * J)

/-- Pitch with the year-dependent increment `t`. The three
baseline pitches are yaw, twice yaw, three times yaw. -/
def pitch (t : A) : A := (2 * i.band.bar + 2) * m.yaw + t

variable [D.Geo.Roots A] (t : A)

/-- Tangential heading at the static reference. -/
def aim : Vec4 A :=
  D.Geo.heading (m.base k i) false (m.pitch i t)

/-- Simple transverse vector chosen so the trial null covector
annihilates it (zero-depth case); this suits `Socket.b`. -/
def transverse : Vec4 A :=
  ![-(m.aim k i t 3), 0, 0, 1]

/-- Pocket trial covector on launch. -/
def trial (l : Launch A) : Vec4 A :=
  let h := m.aim k i t
  ![1, h 1, h 2 + m.H * l 2, h 3]

/-- Launch scalar. -/
def phase (l : Launch A) : A :=
  let h := m.aim k i t
  m.b.pocketUnit^2 * (l 0 + h 1 * l 1 + h 2 * l 2 + m.H * (l 2)^2 / 2)

/-- Null guide. -/
def guide (g : Background A) : Guide A where
  g := g
  q := m.q k i
  lead l := k.jac (m.chart i.south) (m.embed k i l) *ᵥ m.transverse k i t
  j l j := m.b.pocketUnit^2 * m.trial k i t l j.castSucc

/-- Local inverse of the pocket chart through u. -/
def back (south : Bool) (u X : Vec4 A) : Vec4 A :=
  let q := m.b.pocket u
  m.b.unpocket (m.b.unchart (q 1, q 3) (turn south X))

/-- Course through the given label for given metric, in pocket
coordinates (branch anchored at launch). -/
def course (g : Background A) (a : Coord A) : Vec4 A :=
  m.back i.south (m.embed k i a.1) (k.run (m.guide k i t g) a)

/-- Site at the same. -/
def site (g : Background A) (a : Coord A) : Site A :=
  ⟨i.gate, i.south, m.course k i t g a⟩

/-- Course through the middle top, in static geometry at a
signed quarter-length (pocket affine clock). `true` is the
larger z corner. -/
def corner (gate : Gate) (side : Bool) : Site A :=
  m.site k ⟨gate, false, .mid⟩ 0 m.b.gCart
    (![0, 0, m.L^2], if side then m.L/4 else -m.L/4)

/-- Corner point as a (v,z) pair. -/
def tip (gate : Gate) (side : Bool) : A × A :=
  let s := m.corner k gate side
  (m.v s, m.z k s)

end Stone

end

/-! ## Two kits -/

/-- Raw operations with step `τ`. -/
def raw (τ : ℝ) : Kit ℝ where
  pi := Real.pi
  turnOn := Real.smoothTransition
  jac f u := Matrix.of fun i j => Render.difZ τ f u (Pi.single j 1) i
  run := Geod.Raw.Z τ

/-- Operations at zoom. -/
def pen [Zoom] : Kit K where
  pi := K.pi
  turnOn := K.smoothTransition
  jac := T.Glide.jac
  run := Guide.Z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
