module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinMsg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllSSOps

/-!
# Intrinsic kinematics API

Screen equations and their linearization. This file gives the specification;
see `Msg` for conventions.

* The pilot itself solves exactly; the second counterterm needs only two scalars.
* Explicit first-order formula `linmsg` for `dmsg`.
* Screw covariance. Transformation includes arbitrary time origin, axial
  angle, screw rate, clock scale, and inversion. This lets the matching
  algorithm move between oblique and parallel frames even before
  approximation.
* Exact linearized gauge kernels, including affine changes of clock and axial
  angle.
* On Schwarzschild: explicit simplification on the umbilic surface.

All in the zoom field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext WAction Filter
open scoped Matrix

variable [Zoom]

def Knob.Nice (a : Knob) : Prop :=
  SmoothZ a.1 Set.univ

namespace Kin

def site (T : K) : Set (KV 4) := Set.range (face T)

/-- Regular symmetric field around a face cross-section. -/
structure Gentle (T : K) (h : Inn) : Prop where
  smooth : SmoothZ h (site T)
  symm (n) : ∀ᶠ x in nhdsZ (face T n), (h x).IsSymm

structure SkinOK (T : K) (g : Inn) : Prop extends Gentle T g where
  det (n) : (g (face T n)).det ≠ 0
  timelike (n) : 0 < Skin.lsq g conormal (face T n)

/-! ## Explicit derivative -/

def ddpin (p : Pilot) (a b c : Knob) (n : KS2) : KMat 4 4 :=
  let G := p.g (face 0 n)
  let f (A B : KMat 4 4) := Bᵀ * G * A + Aᵀ * G * B
  b.1 n • f (frame a n) (dframe c n) +
    c.1 n • f (frame a n) (dframe b n) +
    (1 + a.1 n) • f (dframe b n) (dframe c n)

def dPlastic (p : Pilot) (g h : Inn) (T : K) (n : KS2) : KMat 4 4 :=
  let H := Skin.mean p.g conormal (face 0 n)
  let x := face T n
  let μ := EE.Spot.vol g
  Skin.dMom μ g conormal h x +
    (4/3 * H * Skin.dArea μ g conormal h x) • Skin.tangent g conormal x +
    (4/3 * H * Skin.area μ g conormal x) • Skin.dTangent g conormal h x

def linfield (p : Pilot) (g h : Inn) (a b c : Knob) (T : K) (n : KS2) : K :=
  9 * (EE.pair (dPlastic p g h T n) (dpin p a c n) +
       EE.pair (plastic p g T n) (ddpin p a b c n))

def linmsg (p : Pilot) (g h : Inn) (a b : Knob) (T : K) : Knob :=
  collect fun c => linfield p g h a b c T

/-! ## Screw maps -/

/-- Rotation around the third axis, and optionally (`b=true`) inversion. -/
def move (b : Bool) (φ : K) (n : KS2) : KS2 :=
  if b then -turn φ n else turn φ n

def moveM (b : Bool) (φ : K) : KMat 4 4 :=
  if b then parityM * rotM φ else rotM φ

def rate (u v : K) (x : KV 4) : KMat 4 4 :=
  Matrix.vecMulVec (u • dt + v • axis x) dt

def kick (L V : K) (x : KV 4) : KMat 4 4 :=
  1 + rate (L - 1) V x

/-- Screw map parameters. Source instant T, target t. -/
structure Screw where
  T : K
  t : K
  b : Bool
  φ : K
  lapse : K
  spin : K

namespace Screw

variable (s : Screw)

def turn (n : KS2) : KS2 := move s.b s.φ n

def angle (x : KV 4) : K := s.φ + s.spin * (x 0 - s.T)

def map (x : KV 4) : KV 4 :=
  ktx (s.t + s.lapse * (x 0 - s.T)) (ksp (moveM s.b (s.angle x) *ᵥ x))

def jac (x : KV 4) : KMat 4 4 :=
  moveM s.b (s.angle x) * kick s.lapse s.spin x

def pull (g : Inn) : Inn := fun x => (s.jac x)ᵀ * g (s.map x) * s.jac x

def knob (a : Knob) : Knob :=
  (a.1 ∘ s.turn, s.lapse * a.2.1, s.lapse * a.2.2 + s.spin)

def dknob (a : Knob) : Knob :=
  (a.1 ∘ s.turn, s.lapse * a.2.1, s.lapse * a.2.2)

def dual (a : Knob) : Knob :=
  ((fun n => s.lapse * a.1 (s.turn n)), a.2)

end Screw

/-- Instantaneous screw parameters for a (possibly nonlinear)
reparameterization of the face. -/
def frameAt (b : Bool) (f α : K → K) (T : K) : Screw :=
  ⟨T, f T, b, α T, difZ f T 1, difZ α T 1⟩

/-- A local change of spacetime chart inducing such a reparameterization. -/
def Warp (s : Screw) (φ : KV 4 → KV 4) : Prop :=
  SmoothZ φ (site s.T) ∧
  0 < s.lapse ∧
  (∀ n, let d := (Cal.Jac φ (face s.T n)).det; if s.b then d < 0 else 0 < d) ∧
  ∃ f α : K → K, SmoothZ (fun t => (f t, α t)) {s.T} ∧ frameAt s.b f α s.T = s ∧
    (∀ᶠ t in nhdsZ s.T, ∀ n, φ (face t n) = face (f t) (move s.b (α t) n))

def Warps (T : K) (φ : KV 4 → KV 4) (g G : Inn) : Prop :=
  ∀ n, ∀ᶠ x in nhdsZ (face T n), G x = (Cal.Jac φ x)ᵀ * g (φ x) * Cal.Jac φ x

/-- Simpler pullback without time scaling or screw rate. -/
def tumble (b : Bool) (φ δ : K) (g : Inn) : Inn := fun x =>
  let M := moveM b φ
  Mᵀ * g (shiftT δ (M *ᵥ x)) * M

def wheel (b : Bool) (φ : K) (a : Knob) : Knob :=
  (a.1 ∘ move b φ, a.2)

/-- Effect on a toric metric of infinitesimal clock and angular rates. -/
def heave (g : Inn) (u v : K) : Inn := fun x =>
  (rate u v x)ᵀ * g x + g x * rate u v x

/-! ## Schwarzschild -/

def sRound : K := (K.sqrt 3)⁻¹
def kRound : K := -sRound / 3

/-- Variation of second form minus k times metric, Euclidean-tangential
projection, at the round background. -/
def roundQ (h : Inn) (T : K) (n : KS2) : KMat 4 4 :=
  let x := face T n
  let N := ktx 0 n.val
  let D := EE.Spot.nabla (schwarz 1) h x
  let E := Matrix.of fun i j => ∑ k, N k * (D i j k + D j i k - D k i j)
  cut n ((sRound/2) • E + (kRound/6 * (N ⬝ᵥ h x *ᵥ N)) • schwarz 1 x - kRound • h x)

def roundTrace (h : Inn) (T : K) (n : KS2) : K :=
  EE.pair (schwarz 1 (face T n))⁻¹ (roundQ h T n)

def roundReply (h : Inn) (T : K) : Knob :=
  (36 * sRound) •
    ((fun n => -roundTrace h T n),
      (∫ᶻ n, -3 * (dt ⬝ᵥ roundQ h T n *ᵥ dt) - roundTrace h T n ∂kArea2),
      (∫ᶻ n, -3 * (dt ⬝ᵥ roundQ h T n *ᵥ axis (face T n)) ∂kArea2))

/-! ## API -/

def SameJet (T : K) (g G : Inn) : Prop :=
  Set.EqOn g G (site T) ∧ Set.EqOn (EE.Spot.dm g) (EE.Spot.dm G) (site T)

structure AtPilot (p : Pilot) : Prop where
  skin (T) : SkinOK T p.g
  gap_self (T n) : gap p p.g stand T n = 0
  msg_self (T) : msg p p.g stand T = 0
  draft_self (T) : (draft p p.g stand T).1 = 0
  dfield_eq {T g h} :
    SkinOK T g → Gentle T h → ∀ a b c n, dfield p g h a b c T n = linfield p g h a b c T n
  dmsg_eq {T g h} :
    SkinOK T g → Gentle T h → ∀ a b, dmsg p g h a b T = linmsg p g h a b T
  msg_nice {T g} {a : Knob} :
    SkinOK T g → a.Nice → (msg p g a T).Nice
  dmsg_nice {T g h} {a b : Knob} :
    SkinOK T g → Gentle T h → a.Nice → b.Nice → (dmsg p g h a b T).Nice
  dmsg_add {T g h k} {a b c : Knob} :
    SkinOK T g → Gentle T h → Gentle T k → a.Nice → b.Nice → c.Nice →
    dmsg p g (h+k) a (b+c) T = dmsg p g h a b T + dmsg p g k a c T
  dmsg_smul {T g h} {a b : Knob} :
    SkinOK T g → Gentle T h → a.Nice → b.Nice → ∀ c : K,
    dmsg p g (c • h) a (c • b) T = c • dmsg p g h a b T
  msg_congr {T g G} : SameJet T g G → ∀ a, msg p g a T = msg p G a T
  dmsg_congr {T g G h H} :
    SkinOK T g → SkinOK T G → Gentle T h → Gentle T H →
    SameJet T g G → SameJet T h H → ∀ a b,
    dmsg p g h a b T = dmsg p G H a b T
  screw_cuts (s : Screw) (a b n) :
    let J := s.jac (face s.T n)
    (∀ h : Inn, cut n (s.pull h (face s.T n)) =
      Jᵀ * cut (s.turn n) (h (face s.t (s.turn n))) * J) ∧
    pin p (s.knob a) n = Jᵀ * pin p a (s.turn n) * J ∧
    dpin p (s.knob a) (s.dknob b) n = Jᵀ * dpin p a b (s.turn n) * J
  screw_msg (s : Screw) {g} {a : Knob} :
    0 < s.lapse → SkinOK s.t g → a.Nice →
    msg p (s.pull g) (s.knob a) s.T = s.dual (msg p g a s.t)
  screw_dmsg (s : Screw) {g h} {a b : Knob} :
    0 < s.lapse → SkinOK s.t g → Gentle s.t h → a.Nice → b.Nice →
    dmsg p (s.pull g) (s.pull h) (s.knob a) (s.dknob b) s.T = s.dual (dmsg p g h a b s.t)
  warp {s φ g G} {a : Knob} :
    Warp s φ → Warps s.T φ g G → SkinOK s.t g → a.Nice →
    (∀ n, let J := s.jac (face s.T n)
          gap p G (s.knob a) s.T n = Jᵀ * gap p g a s.t (s.turn n) * J) ∧
    msg p G (s.knob a) s.T = s.dual (msg p g a s.t)
  screw_self (s : Screw) (x) (hx : x ∈ extAF p.width) :
    s.pull p.g x = (kick s.lapse s.spin x)ᵀ * p.g x * kick s.lapse s.spin x
  clin_tumble (T h a n b φ δ) :
    clin p (tumble b φ δ h) (wheel b φ a) T n =
      (moveM b φ)ᵀ * clin p h a (T + δ) (move b φ n) * moveM b φ
  reply_tumble (T δ : K) {h} {a : Knob} :
    Gentle (T + δ) h → a.Nice → ∀ b φ,
    reply p (tumble b φ δ h) (wheel b φ a) T = wheel b φ (reply p h a (T + δ))
  lie_zero {T X} :
    SmoothZ X (site T) → (∀ t n, X (face t n) = 0) →
    let h := EE.Spot.lieCov X p.g
    Gentle T h ∧ (∀ n, clin p h 0 T n = 0) ∧ reply p h 0 T = 0
  heave_zero (u v T) :
    let h := heave p.g u v
    Gentle T h ∧ (∀ n, clin p h (0, u, v) T n = 0) ∧ reply p h (0, u, v) T = 0

structure Regularity : Prop where
  stand_nice : stand.Nice
  nice_unit (u v : K) : Knob.Nice (0, u, v)
  regular_site {E R : Type} [Reps E R] [Arcs E] {w : ℝ} {h : KV 4 → E} :
    RegAF w h → ∀ T, RegularZ w h (site T)
  gentleAF {w : ℝ} {h : Inn} :
    RegAF w h → (∀ x ∈ extAF w, (h x).IsSymm) → ∀ T, Gentle T h
  gentle_zero (T : K) : Gentle T 0
  gentle_add {T h j} : Gentle T h → Gentle T j → Gentle T (h+j)
  gentle_smul {T h} : Gentle T h → ∀ c : K, Gentle T (c • h)
  screw_map (s : Screw) (n) : s.map (face s.T n) = face s.t (s.turn n)
  screw_jac (s : Screw) (x) : Cal.Jac s.map x = s.jac x
  screw_skin (s : Screw) {g} : 0 < s.lapse → SkinOK s.t g → SkinOK s.T (s.pull g)
  screw_gentle (s : Screw) {h} : Gentle s.t h → Gentle s.T (s.pull h)
  screw_nice (s : Screw) {a : Knob} :
    a.Nice → (s.knob a).Nice ∧ (s.dknob a).Nice ∧ (s.dual a).Nice
  gentle_tumble (T δ : K) {h} : Gentle (T + δ) h → ∀ b φ, Gentle T (tumble b φ δ h)
  nice_wheel {a : Knob} : a.Nice → ∀ b φ, (wheel b φ a).Nice

class CovTheory : Prop where
  regularity [Zoom] : Regularity
  atPilot [Zoom] {p : Pilot} : p.Shape → AtPilot p
  plastic_schwarz [Zoom] (T n) : plastic schwarzPilot schwarzPilot.g T n = 0
  reply_schwarz [Zoom] {T h} :
    Gentle T h → ∀ b, reply schwarzPilot h b T = roundReply h T
  dmsg_germ [Zoom] (p : Pilot) {g G h H : Inn} {T} :
    (∀ n, g =ᶠ[nhdsZ (face T n)] G) → (∀ n, h =ᶠ[nhdsZ (face T n)] H) →
    ∀ a b, dmsg p g h a b T = dmsg p G H a b T

export CovTheory (regularity atPilot reply_schwarz dmsg_germ)

/-! Linearity and first-order facts for immediate use at stationarity. -/

variable [CovTheory] {p : Pilot} {T : K} {h j : Inn} {a b : Knob}

theorem reply_eq (hp : p.Shape) (hh : Gentle T h) (b : Knob) :
    reply p h b T = linmsg p p.g h stand b T :=
  (atPilot hp).dmsg_eq ((atPilot hp).skin T) hh stand b

theorem reply_add (hp : p.Shape) (hh : Gentle T h) (hj : Gentle T j)
    (ha : a.Nice) (hb : b.Nice) :
    reply p (h+j) (a+b) T = reply p h a T + reply p j b T :=
  (atPilot hp).dmsg_add ((atPilot hp).skin T) hh hj regularity.stand_nice ha hb

theorem reply_smul (hp : p.Shape) (hh : Gentle T h) (hb : b.Nice) (c : K) :
    reply p (c • h) (c • b) T = c • reply p h b T :=
  (atPilot hp).dmsg_smul ((atPilot hp).skin T) hh regularity.stand_nice hb c

end Kin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
