module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPigment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Glass

/-!
# The payload for launching

See ADS and qpre. A stage collects fixed geometry shared with
the pulse solves, in particular the reference cones (through both
endpoints). `Payload` packages widths and estimates on the actual metric,
especially its comparison with the regular filling, for use downstream
of the screen solver.

We use `lane` as a through-domain: this reaches the wall and extends a
little beyond. Estimates for the leading rotational symmetry of the
mass insertion are conveniently stated by permitting *any* pair of
stamps and times at a fixed radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo WGeo
open Echo.Rays (Dir)
open scoped Matrix

section
variable [Zoom]

/-- Lab disk point in polar coordinates. -/
def pt (t x : K) (n : KS2) : KV 4 :=
  ktx t ((rho x / 2) • n.1)

/-- Full angle interval with halos. -/
def track (r : ℝ) : Set K := kThick r (Set.Icc 0 wallAngle)

/-- Adjoin a time coordinate. -/
def enlarge (O : KMat 3 3) : KMat 4 4 :=
  Matrix.of (Fin.cons (ktx 1 0) (fun i => ktx 0 (O i)))

end

variable [Request] [Design] [Block]

/-- The closed shell from screen to wall, with halos: relative at
the screen; finer width of choice at the wall. -/
def sea (w r : ℝ) : Set (KV 4) := {p |
  let a := 3 / 2 * massUnit
  let u := krad (space p)
  (a ≤ u ∨ u ∈ relBall w a) ∧ (u ≤ 1 ∨ u ∈ kBall r 1)}

variable [Loom] {A : Type}

structure Stage where
  P : Plan
  Q : KMat 3 3
  w : ℝ
  ν : Phase
  G : Glass

namespace Stage
variable (S : Stage)

def «on» (m : TField A) (θ : Phase) (t x : K) (n : KS2) : A :=
  stamp S.ν m θ (pt t x n)

/-- Evaluate along a cone, offset in stamped time. -/
def pull (m : TField A) (σ : Dir) (α : K) : Rail A :=
  fun q θ x n => S.on m θ (S.G.face σ θ x n + α * q) x n

def stain (g₀ g : LabTen) (θ : Phase) (t x : K) (n : KS2) : KMat 4 4 :=
  bodyR x • (S.on g θ t x n - S.on g₀ θ t x n)

/-- Lab-normalized stationary model. -/
def shape (pilot : Pilot) (x : K) (n : KS2) : KMat 4 4 :=
  let C := enlarge ((2 : K) • S.Qᵀ)
  Cᵀ * pilot.g (ktx 0 (bodyR x • (S.Qᵀ *ᵥ n.1))) * C

structure OK : Prop where
  good : GlyphOK S.P S.Q S.w
  rate : Price 0 S.ν
  start (σ θ n) : S.G.face σ θ 0 n = S.G.vertex
  plus (θ n) : S.G.face .plus θ wallAngle n = S.G.cut .plus n
  minus (θ n) : S.G.face .minus θ wallAngle n = S.G.cut .minus n - K.pi
  cut : S.G.cut .plus = S.G.cut .minus
  cool (σ) : Channel.Cool S.P σ (c 160) (S.G.face σ)
  glyph (σ) : Glyph S.P S.Q S.w σ (fun _ => S.G.face σ)
  price (σ : Dir) (θ x n) (hx : x ∈ track (c 160)) :
    Price (s 570) (S.G.face σ θ x n - σ.val * x)
  radial (σ : Dir) (θ x n) (hx : x ∈ track (c 160)) :
    Price (s 570) (difZ (fun y => S.G.face σ θ y n) x 1 - σ.val)
  angular (σ θ x n) (hx : x ∈ track (c 160)) :
    Price (s 570) (x⁻¹ • KS2.grad (S.G.face σ θ x) n)

def wallBox (σ : Dir) (n : KS2) : Set (K × K × KS2) :=
  kBall (c 170) (σ.val * wallAngle) ×ˢ kBall (c 170) wallAngle ×ˢ kBall S.P.p n

end Stage

structure Payload (S : Stage) (g₀ g : LabTen) (pilot : Pilot) : Prop where
  ready : S.OK
  glyph (σ) : Glyph S.P S.Q S.w σ (S.pull g σ pitch)
  glyph₀ (σ) : Glyph S.P S.Q S.w σ (S.pull g₀ σ pitch)
  close (θ t x n) (hx : x ∈ lane S.w) :
    Price (s 570) (S.on g₀ θ t x n - kBg (pt t x n))
  diff (σ q) (hq : Price 0 q) (θ x n) (hx : x ∈ lane S.w) :
    Price ((s 800 : ℝ) + s 525)
      (S.pull g₀ σ pitch q θ x n - S.on g₀ θ (S.G.face σ θ x n) x n)
  defect (σ θ x n) (hx : x ∈ lane S.w) :
    Price (10 * (s 800 : ℝ)) (S.G.residual S.ν g₀ σ θ x n)
  light (θ t x n) (hx : x ∈ far S.P) : Price 0 (S.stain g₀ g θ t x n)
  uniform (x) (hx : x ∈ far S.P) (θ t) (n : KS2) (θ' t') (n' : KS2)
    (O : KMat 3 3) (ho : Oᵀ * O = 1) (hd : O.det = 1) (hn : O *ᵥ n.1 = n'.1) :
    Price (s 425)
      (S.stain g₀ g θ' t' x n' - enlarge O * S.stain g₀ g θ t x n * (enlarge O)ᵀ)
  model (θ t x n) (hx : x ∈ near S.w) :
    Price (s 500) (S.on g θ t x n - S.shape pilot x n)
  wall (σ n θ) : Hol (fun z => S.on g θ z.1 z.2.1 z.2.2) (S.wallBox σ n)
  neutral (σ n θ θ' t x) (h : (t,x,n) ∈ S.wallBox σ n) :
    S.on g θ t x n = S.on g θ' t x n
  wall_close (σ n θ t x) (h : (t,x,n) ∈ S.wallBox σ n) :
    Price (s 570) (S.on g θ t x n - kBg (pt t x n))

/-! ## Low multipliers for pulse packets -/

/-- The piece near the screen. -/
def cup (w : ℝ) : Set K :=
  {x | (bodyAngle 3 ≤ x ∨ x ∈ relBall w (bodyAngle 3)) ∧
    (x ≤ bodyAngle 6 ∨ x ∈ relBall w (bodyAngle 6))}

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Properties used to multiply pulse packets by a background field. -/
structure Linseed (S : Stage) (m : TField A) : Prop where
  bound : ∃ p, ∀ (θ) (x) (_ : x ∈ sea S.w (c 180)), Price p (m θ x)
  lifts_coord (i : Cart.Index A) :
    LiftsOn (fun z => Cart.coord (m z.1 z.2) i) (Set.univ ×ˢ sea S.w (c 180))
  per : PerT m (sea S.w (c 180))
  deck : DeckT m (sea S.w (c 180))
  time (θ t x) (hx : ktx t x ∈ sea S.w (c 180)) :
    Hol (fun u => stamp S.ν m θ (ktx u x)) (kBall (c 160) t)
  stretch (σ) : Glyph S.P S.Q S.w σ (S.pull m σ (mon (c 165)))
  neutral (θ θ' t x n) (hx : x ∈ cup S.w) : S.on m θ t x n = S.on m θ' t x n
  compact (θ t x n) (hx : x ∈ cup S.w) :
    Hol (fun z => S.on m θ t z.1 (yaw S.Q z.2.1 z.2.2))
      (relBall S.w x ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
