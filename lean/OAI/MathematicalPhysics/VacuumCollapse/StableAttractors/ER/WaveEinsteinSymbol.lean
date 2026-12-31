module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef

/-!
# Einstein symbols, TT components, action drifts and damping

V A2, E1.1–2 and Stock.1, EHigh.3.

* Simultaneous splitting for the constraint symbol and gauge symbol, using
  a second null covector paired to one with the frequency. For temporal
  coordinates the canonical second covector is in the span with dt.
* Action drifts: the transport generators after removing scalar transport
  (of the scalar wave equation for the physical metric); parameter at
  affine velocity for the rescaled metric.
* Pointwise damping, with the fixed direction-independent norm fields
  for Stock.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

abbrev Two (R : Type*) := Fin 2 → R
abbrev Basis2 (R : Type*) := Two (Four R)

namespace Raw

variable {R : Type*} [CommRing R]

/-- Inverse metric pair. -/
def IsInv (g u : Ten R) : Prop :=
  ∀ i j, ∑ k, unpack g i k * unpack u k j = if i = j then 1 else 0

def bil (g : Ten R) (v w : Four R) : R :=
  ∑ i, ∑ j, unpack g i j * v i * w j

def quad (u : Ten R) (ξ : Four R) : R := bil u ξ ξ

variable [Algebra ℚ R]

def pair (u h k : Ten R) : R := tr (raiseBoth u h) k

/-- DeWitt pairing. On Lorenz polarizations at null frequency,
equal to the TT screen pairing. -/
def deWitt (u h k : Ten R) : R :=
  pair u h k - half * tr u h * tr u k

/-- Constraint principal symbol without i. -/
def symC (u : Ten R) (ξ : Four R) (h : Ten R) : Four R :=
  mv h (mv u ξ) - (half * tr u h) • ξ

/-- Gauge generator principal symbol without i. -/
def symJ (g : Ten R) (ξ v : Four R) : Ten R :=
  (2 : R) • symMul ξ (mv g v)

/-- Einstein symbol (with i²). -/
def symEin (g u : Ten R) (ξ : Four R) (h : Ten R) : Ten R :=
  rev g u ((half * quad u ξ) • h - symMul ξ (symC u ξ h))

/-! ## Null splitting -/

structure PairNull (u : Ten R) (ξ η : Four R) : Prop where
  left : quad u ξ = 0
  right : quad u η = 0
  paired : bil u ξ η = 1

/-- A second null covector, given ζ with bil u ξ ζ = 1. -/
def partner (u : Ten R) (ξ ζ : Four R) : Four R :=
  ζ - (half * quad u ζ) • ξ

/-- Right inverse of symC. -/
def liftC (g u : Ten R) (ξ η c : Four R) : Ten R :=
  rev g u ((2 : R) • symMul η c - bil u ξ c • symMul η η)

/-- Left inverse of symJ. -/
def readX (u : Ten R) (ξ η : Four R) (h : Ten R) : Four R :=
  let n := mv u η
  mv u (mv h n - (half * bil h n n) • ξ)

/-- Middle projection (TT component). -/
def projTT (g u : Ten R) (ξ η : Four R) (h : Ten R) : Ten R :=
  h - liftC g u ξ η (symC u ξ h) - symJ g ξ (readX u ξ η h)

/-- Orthonormal screen representatives (no choice of partner required). -/
structure Screen (g : Ten R) (ξ : Four R) (e : Basis2 R) : Prop where
  ker : ∀ i, ξ ⬝ᵥ e i = 0
  ortho : ∀ i j, bil g (e i) (e j) = if i = j then 1 else 0

/-- TT coordinates. Pack `[[a,b],[b,−a]]` as `[a,b]`. -/
def readTT (e : Basis2 R) (h : Ten R) : Two R :=
  ![half * (bil h (e 0) (e 0) - bil h (e 1) (e 1)), bil h (e 0) (e 1)]

def liftTT (g : Ten R) (e : Basis2 R) (v : Two R) : Ten R :=
  let x := mv g (e 0)
  let y := mv g (e 1)
  v 0 • (symMul x x - symMul y y) + (2 * v 1) • symMul x y

/-- Adapt screen representatives also to partner η. -/
def adapt (u : Ten R) (ξ η : Four R) (e : Basis2 R) : Basis2 R :=
  fun i => e i - (η ⬝ᵥ e i) • mv u ξ

/-! ## Action drifts

Propagation velocity l = u ξ, no division by l⁰ here.
For the X and C waves we use vector and covector components respectively.
The tension argument w = C lets us avoid metric derivatives.

Multiply the drift by −2 to get the first-order symbol (without i)
when the equation (before acceleration normalization, i.e. with
principal coefficient u) is written as scalar physical box (times
square-scale) plus lower order terms, on the left side.
-/

def eDrift (g u : Ten R) (p : Four (Ten R)) (a : Aux R)
    (ξ : Four R) (h : Ten R) : Ten R :=
  (-half : R) • (eFirst g u p a (fun i => ξ i • h)
    + (trConn u a (C g u p a) ⬝ᵥ ξ) • h)

def xDrift (u : Ten R) (a : Aux R) (w ξ v : Four R) : Four R :=
  (-half : R) • (xFirst u a w (fun i => ξ i • v) + (trConn u a w ⬝ᵥ ξ) • v)

def cDrift (g u : Ten R) (a : Aux R) (w ξ c : Four R) : Four R :=
  (-half : R) • (cFirst g u a w (fun i => ξ i • c) + (trConn u a w ⬝ᵥ ξ) • c)

/-- Affine metric variation along ray. -/
def gDrift (u : Ten R) (p : Four (Ten R)) (ξ : Four R) : Ten R :=
  ∑ i, mv u ξ i • p i

/-- Frequency drift. -/
def freqDrift (u : Ten R) (p : Four (Ten R)) (ξ : Four R) : Four R :=
  fun i => half * bil (p i) (mv u ξ) (mv u ξ)

/-- Spin of parallel transport in a screen frame e, dot e = de along ray. -/
def spin (g u : Ten R) (p : Four (Ten R)) (ξ : Four R) (e de : Basis2 R) : R :=
  bil g (e 0) (de 1 + (fun k => bil (gamma u p k) (mv u ξ) (e 1)))

/-- TT coordinate drift in rotating frame, twice spin ω. -/
def ttDrift (ω : R) (v : Two R) : Two R :=
  (2 * ω) • ![-v 1, v 0]

end Raw

/-- Canonical time partner. -/
def timePartner (u : Ten ℝ) (ξ : X 4) : X 4 :=
  Raw.partner u ξ ((Raw.mv u ξ 0)⁻¹ • dtCov)

/-! ## Pointwise damping -/

/-- Squared-norm matrices, for vectors and covectors respectively. -/
abbrev Norms := Ten ℝ × Ten ℝ

/-- Strict inequality for instantaneous norm-squared decay at rate 200,
on all future null frequencies. -/
def StrictOne (u N : Ten ℝ) (dN : Four (Ten ℝ)) (drift : X 4 → X 4 → X 4) : Prop :=
  ∀ ξ : X 4, Raw.quad u ξ = 0 → 0 < Raw.mv u ξ 0 → ∀ v : X 4, v ≠ 0 →
    Raw.quad (Raw.gDrift u dN ξ) v + 2 * Raw.bil N v (drift ξ v) <
    -200 * Raw.mv u ξ 0 * Raw.quad N v

structure Strict (g : Ten ℝ) (a : Aux ℝ) (w : X 4) (n : Norms) (dn : Four Norms) : Prop where
  posX : Mat.PosDef (unpack n.1)
  posC : Mat.PosDef (unpack n.2)
  dampX : StrictOne (invTen g) n.1 (fun i => (dn i).1) (Raw.xDrift (invTen g) a w)
  dampC : StrictOne (invTen g) n.2 (fun i => (dn i).2) (Raw.cDrift g (invTen g) a w)

def Frozen.Damped (s : Frozen) (g : TenF) (n : X 4 → Norms) (x : X 4) : Prop :=
  Strict (g x) (s.a x) (s.C g x) (n x) (grad4 n x)

/-- Rest norm pair. -/
def rest (g : Ten ℝ) (T : X 4) : Norms :=
  let f := 2 / Raw.quad g T
  let t := Raw.mv g T
  (g - f • Raw.symMul t t, invTen g - f • Raw.symMul T T)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
