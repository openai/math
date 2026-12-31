module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Wave
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] [p : Params]

/-- Price at priority q. -/
abbrev cost (q : ℚ) : ℝ := Real.exp (p.B q)

/-- Common lattice (mesh count unit `m`, oblique shift `ε`, tilt step
`α`). Used relative to a label frame on which `kx` plays the role of
the vertical covector dz. -/
structure Lattice where
  m : 𝓡
  ε : 𝓡
  α : 𝓡

namespace Lattice

variable (l : Lattice)

structure Good : Prop where
  integer : l.m ∈ cInt
  pos : 0 < l.m
  mesh : ‖l.m‖ = cost 329.5
  shift : ‖l.ε‖ ≤ (cost 401)⁻¹
  tilt : ‖l.α‖ = (cost 365)⁻¹
  tilt_pos : 0 < l.α

def keys := irange (-2 * l.m) (2 * l.m)
/-- Coefficient of `ky`; close to one. -/
def ν (j : 𝓡) := 1 - l.ε * (j / l.m)

/-- Covector at grid key j and tilt selector c ∈ {0, ±1}. -/
def wave (R : GramTriple) (j c : 𝓡) :=
  R.ky - (j / l.m) • (R.kx + l.ε • R.ky) + (c * l.α) • R.kd

end Lattice

abbrev Path := 𝓡 → AsymptoticMatrix3

/-- Terminal shear stress for `kx` launch. Instantaneous (Darboux)
response, suppressing any scalar angular factor; no claim that it
solves the tangent equation on arbitrary backgrounds. -/
def probe (l : Lattice) (R : GramTriple) (j c : 𝓡) (F : Path) : Path :=
  let s := Stroke.flash F (l.wave R j c) R.kx
  fun t => vecMulVec (s.N t) (s.N t)

/-- Prepend one stroke to an observation.
`w` denotes the clock rate (and increment of axial vorticity). -/
def thenProbe (l : Lattice) (R : GramTriple) (launch j w : 𝓡) (next : Path → Path)
    (F : Path) : Path :=
  let s := Stroke.flash F (l.wave R j 0) ((w / l.ν j) • R.kx)
  s.pass launch (next (s.child launch))

abbrev TiltCode (b : 𝓡) := b = 0 ∨ b = 1 ∨ b = -1

/-- Four stroke settings and one terminal probe direction. -/
structure Atom where
  key : Fin 4 → 𝓡
  rate : Fin 4 → AsymptoticVector3 → 𝓡
  probeKey : 𝓡
  tilt : 𝓡

namespace Atom

/-- Recursion: at each stroke pass down the child deformation,
then pass back the stress. -/
def response (a : Atom) (l : Lattice) (x : AsymptoticVector3) (R : GramTriple)
    (launch : 𝓡) : Path → Path :=
  let step := fun i => thenProbe l R launch (a.key i) (a.rate i x)
  step 0 (step 1 (step 2 (step 3 (probe l R a.probeKey a.tilt))))

structure Valid (a : Atom) (l : Lattice) : Prop where
  keys i : a.key i ∈ l.keys
  probe : a.probeKey ∈ l.keys
  tilt : TiltCode a.tilt

end Atom

section
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]

/-- Valid array of atoms. -/
structure AtomArray (D : Set I) (Ω : Set AsymptoticVector3) (l : Lattice) (g : I → Atom) : Prop where
  atoms : ∀ i ∈ D, (g i).Valid l
  key j : NearlyInternalOn (fun i => (g i).key j) D
  rate j : NearlyInternalOn (fun p => (g p.1).rate j p.2) (D ×ˢ Ω)
  probe : NearlyInternalOn (fun i => (g i).probeKey) D
  tilt : NearlyInternalOn (fun i => (g i).tilt) D

end

/-- A list of atom templates. -/
structure Book where
  size : 𝓡
  get : 𝓡 → Atom

namespace Book

variable (b : Book)

def tags := irange 0 (b.size - 1)

structure Valid (l : Lattice) (Ω : Set AsymptoticVector3) :
    Prop extends AtomArray b.tags Ω l b.get where
  pos : 0 < b.size
  integer : b.size ∈ cInt
  size : ‖b.size‖ ≤ cost 329.9

end Book

/-- Signed weights, tag × material label. -/
abbrev Weights := 𝓡 → AsymptoticVector3 → 𝓡

/-- Deliver by summing responses with the given static weights. -/
def Book.response (b : Book) (l : Lattice) (w : Weights)
    (x : AsymptoticVector3) (R : GramTriple) (launch : 𝓡) (F : Path) : Path :=
  fun t => isum 0 (b.size - 1) fun i =>
    w i x • (b.get i).response l x R launch F t

/-- Regularity payment for an entire assignment of weights:
joint near-internality and individual label ray price. -/
structure Paid (s : Sheet AsymptoticVector3) (b : Book) (w : Weights) (A : ℝ) : Prop where
  ni : NearlyInternalOn (fun p => w p.1 p.2) (b.tags ×ˢ s.dom)
  loan : ∀ i ∈ b.tags, LineExtensionBound s (w i) A

/-!
## Pulse journey

Common base journey. The estimates we need are particularly simple:
depth-weighted sizes of F columns, ordinary sup on `F' F⁻¹`. Need filing
on a time width but it may be arbitrarily thin for slow orders.
-/

/-- Isotropic spatial directions. -/
def ball (q : ℚ) : Set AsymptoticVector3 := {v | ‖v‖ < (cost q)⁻¹}

/-- Spatial test directions at actuator rates. -/
def tips : Set AsymptoticVector3 := {v | ‖v‖ < (cost 407)⁻¹ ∧ ‖v 2‖ < (cost 409)⁻¹}

/-- Timing and arena. No internality assumption on `depth`. -/
structure Route where
  Ω : Set AsymptoticVector3
  U : Set 𝓡
  depth : 𝓡 → ℝ
  launch : 𝓡
  finish : 𝓡
  /-- Pulse gate times (depths 306, 318, 321) with margin `gap` -/
  axial : 𝓡
  mixed : 𝓡
  plane : 𝓡
  gap : 𝓡

namespace Route

variable (r : Route)

/-- At this gate we pass through the depth range for priority q,
holding there through a buffer of size `gap`. On a good route, depth
is nonincreasing, so (for separated prices) the plane gate is *earliest*
and axial *latest* (reverse of the tensor filling order). -/
structure Gate (t : 𝓡) (q : ℚ) : Prop where
  start : r.launch < t - r.gap
  stop : t + r.gap < r.finish
  lower : cost (q - 0.05) ≤ r.depth (t + r.gap)
  upper : r.depth (t - r.gap) ≤ cost (q + 0.05)

structure Good : Prop where
  room : ∀ x ∈ r.Ω, ∀ v ∈ ball 404.5, x + v ∈ r.Ω
  time : ∃ δ > (0 : ℝ), ∀ t ∈ r.U, ∀ h : 𝓡, ‖h‖ < δ → t + h ∈ r.U
  ord : r.U.OrdConnected
  small : ∀ t ∈ r.U, ‖t‖ ≤ 1
  launch : r.launch ∈ r.U
  finish : r.finish ∈ r.U
  extra : ∀ t ∈ r.U, r.finish ≤ t → ‖t - r.finish‖ ≤ (cost 327)⁻¹
  gap_pos : 0 < r.gap
  gap : ‖r.gap‖ = (cost 307)⁻¹
  depth : ∀ t ∈ r.U, r.depth t ∈ Icc 1 (cost 403.5)
  flat : ∀ t ∈ r.U, ∀ u ∈ r.U, ‖u - t‖ < (cost 307)⁻¹ → r.depth u = r.depth t
  nearer : AntitoneOn r.depth r.U
  collar : ∀ t ∈ r.U, t ≤ r.launch → r.depth t = r.depth r.launch
  axial : r.Gate r.axial 306
  mixed : r.Gate r.mixed 318
  plane : r.Gate r.plane 321

def land (W : Set AsymptoticVector3) : Sheet AsymptoticVector3 := ⟨r.Ω, fun _ => W⟩

/-- Space-time directions tested separately. `D` the time domain. -/
def sheet (D : Set 𝓡) (δ : ℝ) (W : Set AsymptoticVector3) : Sheet (𝓡 × AsymptoticVector3) :=
  ⟨D ×ˢ r.Ω, fun _ => {v | (v.2 = 0 ∧ ‖v.1‖ < δ) ∨ (v.1 = 0 ∧ v.2 ∈ W)}⟩

/-- Filed with some uniform time width. -/
def Thin {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (W : Set AsymptoticVector3) (f : 𝓡 × AsymptoticVector3 → E) : Prop :=
  ∃ δ > 0, HasLineExtensionBound (r.sheet r.U δ W) f

end Route

/-- Common stage inputs. -/
structure Scene where
  run : Route
  basis : AsymptoticVector3 → GramTriple
  F : 𝓡 × AsymptoticVector3 → AsymptoticMatrix3

namespace Scene

variable (s : Scene)

/-- At one label. -/
def path (x : AsymptoticVector3) : Path := fun t => s.F (t, x)

/-- Moving label frame. -/
def frame (x : AsymptoticVector3) (t : 𝓡) := (s.basis x).push (s.path x t)

/-- Eulerian rate matrix. -/
def grad (x : AsymptoticVector3) : Path :=
  fun t => dirDerivWithin univ 1 (s.path x) t * (s.path x t)⁻¹

structure Sizes (x : AsymptoticVector3) (t : 𝓡) : Prop where
  fst : ‖(s.frame x t).x‖ ≤ cost 307 * s.run.depth t ^ 2
  snd : ‖(s.frame x t).y‖ ≤ cost 307 / s.run.depth t
  ax : ‖(s.frame x t).d‖ ≤ cost 307 / s.run.depth t
  grad : ‖s.grad x t‖ ≤ cost 307

structure Good : Prop where
  run : s.run.Good
  basis : LineExtensionBound (s.run.land (ball 404.5)) s.basis (cost 307)
  orientation : ∀ x ∈ s.run.Ω, (s.basis x).Ω = -1
  filed : s.run.Thin (ball 404.5) s.F
  det : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, (s.path x t).det = 1
  sizes : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, s.Sizes x t

/-- Book response for this scene. -/
def deliver (l : Lattice) (b : Book) (w : Weights) (x : AsymptoticVector3) :=
  b.response l w x (s.basis x) s.run.launch (s.path x)

end Scene

/-!
## Slow pulse prescription

Paper III §§RO.w,m,x. Together with the fast column order these
scores are inputs to the positivity clearing of §§RO.s,r.

Input journeys may use the shortened launch (and contain times both
a little before launch and after finish). Scores do **not** include
a final taper; can multiply all weights by the same squared label cutoff in
applications.
-/

abbrev StressField := 𝓡 × AsymptoticVector3 → AsymptoticMatrix3

/-- Slow data. `spin` for the part fixed before taking new orders
(scalar Γ in Γ a D Π). `vort` for the axial vorticity constraint. -/
structure Charge where
  spin : 𝓡 → 𝓡
  a : AsymptoticVector3 → 𝓡
  vort : AsymptoticVector3 → 𝓡
  activate : 𝓡

/-- Work integral; −2/3 times this is the work baseline before multiplying by a. -/
def Charge.work (c : Charge) (s : Scene) (x : AsymptoticVector3) (t : 𝓡) :=
  intervalIntegral s.run.launch t (fun u => (s.frame x u).D * dirDerivWithin univ 1 c.spin u)

/-- Work sign is only on labels where spin can be used. -/
structure Charge.Good (c : Charge) (s : Scene) : Prop where
  spin : s.run.Thin (ball 404.5) (fun p => c.spin p.1)
  start : ∀ t ∈ s.run.U, t ≤ s.run.axial + s.run.gap → c.spin t = 0
  slope : ∀ t ∈ s.run.U, ‖dirDerivWithin univ 1 c.spin t‖ ≤ cost 307
  a : LineExtensionBound (s.run.land (ball 404.5)) c.a (cost 307)
  nonneg : ∀ x ∈ s.run.Ω, 0 ≤ c.a x
  vort : LineExtensionBound (s.run.land (ball 404.5)) c.vort (cost 307)
  activate : s.run.axial + s.run.gap ≤ c.activate
  work : ∀ x ∈ s.run.Ω, c.a x ≠ 0 → ∀ t ∈ s.run.U, c.work s x t ≤ 0
  full : ∀ x ∈ s.run.Ω, c.a x = 1 → ∀ t ∈ s.run.U, c.activate ≤ t →
    (cost 307)⁻¹ ≤ ‖c.work s x t‖

/-- Γ a D Π. -/
def Charge.target (c : Charge) (s : Scene) (p : 𝓡 × AsymptoticVector3) :=
  let R := s.frame p.2 p.1
  (c.spin p.1 * c.a p.2 * R.D) • Stroke.projector R.d

/-- Admissible ordinary order. -/
structure Ordinary (s : Scene) (c : Charge)
    (Z : StressField) (A : ℝ) : Prop where
  price : A ∈ Icc 1 (cost 311)
  filed : s.run.Thin tips Z
  size : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, ‖Z (t, x)‖ ≤ A
  deriv : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U,
    ‖dirDerivWithin univ 1 (fun u => Z (u, x)) t‖ ≤ cost 316.5
  symm : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, (Z (t, x)).IsSymm
  support : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, Z (t, x) ≠ 0 →
    c.a x = 1 ∧ c.activate < t

/-- Matching at all times, pointwise modulo isotropic stress. -/
def Fits (s : Scene) (l : Lattice) (b : Book) (w : Weights)
    (U : StressField) :=
  ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U,
    ∃ c : 𝓡, ‖s.deliver l b w x t - U (t, x) - c • 1‖ ≤ (cost 316)⁻¹

/-- Slow template bounds. The rate sum clears axial vorticity on
every template needing a tilt. -/
structure SlowBook (s : Scene) (l : Lattice) (c : Charge) (b : Book) : Prop where
  valid : b.Valid l s.run.Ω
  rates : ∀ i ∈ b.tags, ∀ j,
    LineExtensionBound (s.run.land (ball 404.5)) ((b.get i).rate j) (cost 325)
  cleared : ∀ i ∈ b.tags, (b.get i).tilt ≠ 0 → ∀ x ∈ s.run.Ω,
    c.vort x + ∑ j, (b.get i).rate j x = 0

/-- New weights (w') answering one order. At genuinely tilted atoms
require relative bounds against the old weights (w). -/
structure SlowIssue (s : Scene) (l : Lattice) (b : Book) (w : Weights)
    (Z : StressField) (A : ℝ) (w' : Weights) : Prop where
  paid : Paid (s.run.land tips) b w' (cost 365.5)
  fits : Fits s l b w' Z
  relative : ∀ i ∈ b.tags, (b.get i).tilt ≠ 0 → ∀ x ∈ s.run.Ω,
    ‖w' i x‖ ≤ A * cost 308 * ‖w i x‖

/-- Book and old weights set once; then any ordinary order
can be issued. Genuine tilt requires strict positivity (including
a valuation guard) in the old plan. -/
structure SlowPlan (s : Scene) (l : Lattice) (c : Charge) (b : Book) (w : Weights) : Prop where
  slow : SlowBook s l c b
  paid : Paid (s.run.land (ball 406)) b w (cost 365.5)
  positive : ∀ i ∈ b.tags, (b.get i).tilt ≠ 0 → ∀ x ∈ s.run.Ω,
    0 < w i x ∧ (cost 365.5)⁻¹ ≤ ‖w i x‖
  fits : Fits s l b w (c.target s)
  issue : ∀ Z A, Ordinary s c Z A → ∃ w', SlowIssue s l b w Z A w'

/-!
## Fast pulse order

Paper III §RO.b applied to E journeys. A separate template list
for compact fast commands on one window (one wave at a time).
Order must already be trace-free and plane; match through a temporal
band, not demanding the error itself be traceless.
-/

/-- Window data. `sharp` is the critical width for fast continuation;
`l` is a clock rate (a lower bound on its tuning to `1/(D * sharp)`
required where the cutoff is nonzero; adjustment allowed via the
label cutoff). `κ` sets rate slack, unit valuation but infinitesimal
in the ordinary real comparison. -/
structure Window where
  dom : Set 𝓡
  a : 𝓡
  b : 𝓡
  l : 𝓡
  κ : 𝓡
  sharp : 𝓡
  /-- Larger cutoff for rate safety, 1 where order placed. -/
  larger : AsymptoticVector3 → 𝓡

/-- Time width for booking packet masks, much wider than `sharp`. -/
def Window.tower (w : Window) (r : Route) :=
  r.sheet w.dom (cost 308)⁻¹ tips

structure Window.Good (w : Window) (s : Scene) : Prop where
  start : w.a ∈ w.dom
  stop : w.b ∈ w.dom
  duration : w.a < w.b
  times : w.dom ⊆ s.run.U
  ord : w.dom.OrdConnected
  room : ∀ t ∈ w.dom, ∀ h : 𝓡, ‖h‖ < (cost 308)⁻¹ → t + h ∈ w.dom
  late : ∀ t ∈ w.dom, s.run.axial < t
  sharp_pos : 0 < w.sharp
  sharp : ‖w.sharp‖ = (cost 328)⁻¹
  rate_pos : 0 < w.l
  rate : ‖w.l‖ * ‖w.sharp‖ ∈ Icc (cost 307)⁻¹ (cost 307)
  slower : Orr.SmallLag w.κ
  larger : LineExtensionBound (s.run.land (ball 404.5)) w.larger (cost 307)
  cutoff : ∀ x ∈ s.run.Ω, w.larger x ∈ Icc 0 1
  tuned : ∀ x ∈ s.run.Ω, w.larger x ≠ 0 →
    ∀ t ∈ Icc w.a w.b, 1 - w.κ ≤ (s.frame x t).D * w.l * w.sharp
  tall : HasLineExtensionBound (w.tower s.run) s.F

/-- A mask times a scalar signal. -/
structure Packet where
  mask : StressField
  wave : 𝓡 → 𝓡

def Packet.target (p : Packet) (x : AsymptoticVector3) (t : 𝓡) :=
  p.wave t • p.mask (t, x)

/-- Signal: an Orr crest on a strictly inner interval. Polarization
(mask): cheap on the tall width; traceless, plane, supported where the
larger cutoff is one. -/
structure Packet.Valid (s : Scene) (w : Window) (b : Packet) : Prop where
  signal : ∃ e g h : 𝓡, w.a < e ∧ e ≤ g ∧ g < w.b ∧
    (cost 308)⁻¹ ≤ ‖e - w.a‖ ∧ (cost 308)⁻¹ ≤ ‖g - w.b‖ ∧
    0 < h ∧ ‖h‖ ∈ Icc (cost 313)⁻¹ (cost 311.99)⁻¹ ∧
    ∃ A ≤ cost 311.9, Orr.Crest w.sharp h e g b.wave A
  bill : LineExtensionBound (w.tower s.run) b.mask (cost 311.9)
  symm : ∀ x ∈ s.run.Ω, ∀ t ∈ w.dom, (b.mask (t, x)).IsSymm
  trace : ∀ x ∈ s.run.Ω, ∀ t ∈ w.dom, (b.mask (t, x)).trace = 0
  plane : ∀ x ∈ s.run.Ω, ∀ t ∈ w.dom, b.mask (t, x) *ᵥ (s.frame x t).d = 0
  supported : ∀ x ∈ s.run.Ω, ∀ t ∈ w.dom, b.mask (t, x) ≠ 0 → w.larger x = 1

/-- Clock is the last of four strokes. -/
structure FastBook (s : Scene) (l : Lattice) (w : Window) (b : Book) : Prop where
  valid : b.Valid l s.run.Ω
  tilt : ∀ i ∈ b.tags, (b.get i).tilt = 0
  keys : ∀ i ∈ b.tags, (b.get i).key = 0
  blanks : ∀ i ∈ b.tags, ∀ j, j ≠ 3 → (b.get i).rate j = 0
  clocks : ∀ i ∈ b.tags, ∃ r : 𝓡, |r| ≤ w.l ∧ ∀ x, (b.get i).rate 3 x = r

/-- Weights answering one packet order. Quiet where the order mask
is absent, and output supported in time. Match through sharp width. -/
structure FastIssue (s : Scene) (l : Lattice) (b : Book) (w : Window)
    (z : Packet) (weights : Weights) : Prop where
  paid : Paid (s.run.land tips) b weights (cost 329.9)
  quiet : ∀ x ∈ s.run.Ω, (∀ t ∈ w.dom, z.mask (t, x) = 0) →
    ∀ i ∈ b.tags, weights i x = 0
  compact : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, t ∉ Icc w.a w.b →
    s.deliver l b weights x t = 0
  error : ∀ x ∈ s.run.Ω, LineExtensionBound ((Orr.band w.sharp).restrict w.dom)
    (s.deliver l b weights x - z.target x) (cost 311.95)⁻¹

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
