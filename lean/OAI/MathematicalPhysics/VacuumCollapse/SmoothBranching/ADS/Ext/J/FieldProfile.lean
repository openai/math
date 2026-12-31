module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.JPlane

/-!
# Fields at glider stations

Here are common notions for calculations in the collar of an oscillator station.
We use a moving Penrose chart `(Y, U, x, s)` (coordinate order 0, 1, 2, 3): the
normalized plane screen is in the `Y, x` directions; the circuit has
length `2π` in `s`. Unless making a further local change of frame, the
stationary pilot metric is Gaussian normal in `x`.

Profiles are **actual fields** on this chart. The frequency label in `Flo`
is encoded by equivariance, including the twist in `s` (one needs the
twist rule for *every K integer*). Thus even extremely high-frequency
equations use just the ordinary differential and pairing operations.

See ADS jfabric (pitch, plane, clock labels), jbelt (station raw,
gauges, jump and loading), janchor, also the emission stations (demit),
and F, E12.

This file is vocabulary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom] {A : Type}

/-! ## Regularity and symmetry -/

/-- Baseline regularity. Liftable and uniformly regular at some price
width. No price bound (so, for instance, polynomials qualify). -/
def Reg {B R S : Type} [Sub A] [Prices A] [Arcs A] [Arcs B]
    [Reps A R] [Reps B S] (f : A → B) : Prop :=
  ∃ w, UniformZ w f

section
variable {B R S : Type} [Sub A] [Prices A] [Arcs A] [Arcs B]
         [Reps A R] [Reps B S] {f : A → B}

theorem Reg.lifts (h : Reg f) : Lifts f :=
  let ⟨_, h⟩ := h
  h.lifts

theorem Reg.holAt (h : Reg f) (x : A) : HolAt f x :=
  let ⟨_, h⟩ := h
  ⟨_, h.hol x⟩

end

/-- Bounded support in the normal variable. -/
def Short [Zero A] (f : K4 → A) : Prop :=
  ∃ p, ∀ X, f X ≠ 0 → Price p (X 2)

/-- Translate in `Y, U` and around the circuit. -/
def shift4 (y u k : K) : K4 :=
  ![y, u, 0, 2 * K.pi * k]

/-- Character factor in translation. -/
def ph (l : Label) (y u k : K) : KC :=
  KC.phase (l.b * y + l.q * u + 2 * K.pi * (l.ell * k))

/-- Translation symmetry at the given label. -/
def Flo [SMul KC A] (l : Label) (f : K4 → A) : Prop :=
  ∀ X y u k, IntK k → f (X + shift4 y u k) = ph l y u k • f X

/-- Uncharged: stationary, periodic. Also for K-valued fields. -/
def Still (f : K4 → A) : Prop :=
  ∀ X y u k, IntK k → f (X + shift4 y u k) = f X

/-- Regular profile, with bounded support in `x`, equivariant. -/
structure Profile {R : Type} [Arcs A] [Reps A R] [Zero A] [SMul KC A]
    (l : Label) (f : K4 → A) : Prop where
  reg : Reg f
  short : Short f
  flo : Flo l f

/-- Normal-circuit section at `Y=U=0`. -/
def section4 (x s : K) : K4 :=
  ![0, 0, x, s]

/-! ## Pairings -/

/-- Normal integral and circuit mean on the zero section.
Typically applied at zero label (then the section choice doesn't matter).
Order: normal integral, then circuit mean. -/
def pave [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K4 → A) : A :=
  ∫ᶻ s, (∫ᶻ x, f (section4 x (2 * K.pi * s))) ∂unitZ

/-- Pair tensor fields by the zero-section integral (bilinear). -/
def couple (u v : MF) : KC :=
  pave (fun X => EE.pair (u X) (v X))

/-! ## Tensor fields -/

section
variable (f : K4 → Matrix (Fin 4) (Fin 4) A)

/-- Symmetric tensor field. -/
def SymF : Prop :=
  ∀ X, (f X).IsSymm

end

section
variable [Zero A]

/-- Symmetric with zero row at the given index. -/
structure Pinned (a : Fin 4) (f : K4 → Matrix (Fin 4) (Fin 4) A) : Prop where
  sym : SymF f
  row : ∀ X j, f X a j = 0

/-- Light gauge (no U slots). -/
abbrev Light (f : K4 → Matrix (Fin 4) (Fin 4) A) : Prop :=
  Pinned 1 f

/-- Gaussian tangent (no x slots). -/
abbrev NormalF (f : K4 → Matrix (Fin 4) (Fin 4) A) : Prop :=
  Pinned 2 f

end

/-- Kill a row and a column; useful for expressing the Euler equations on
pinned tensors. -/
def keepOff (a : Fin 4) (f : MF) : MF :=
  fun X => Matrix.of fun i j => if i = a ∨ j = a then 0 else f X i j

/-- Complex conjugation (without transposing indices). -/
def bar (f : MF) : MF :=
  fun X => (f X).map conj

/-! ## Reversal and dilations

Diagonal frame changes used between Penrose scales, and for
reversal. Branches of a nonlinear calculation can reverse as families
even when they aren't individually reversal invariant.
-/

/-- Reversal signs on the moving chart: negate toric coordinates
and circuit, preserve the normal coordinate. -/
def revWeight : K4 := ![-1, -1, 1, -1]

/-- Reversal pullback (for fields **or** densities). Not conjugating. -/
def revF [SMul K A] (f : K4 → Matrix (Fin 4) (Fin 4) A)
    (X : K4) : Matrix (Fin 4) (Fin 4) A :=
  Matrix.of fun i j => (revWeight i * revWeight j) • f (rev X) i j

/-- Penrose transformation of metric fields. -/
def penF [SMul K A] (a : K) (f : K4 → Matrix (Fin 4) (Fin 4) A)
    (X : K4) : Matrix (Fin 4) (Fin 4) A :=
  Matrix.of fun i j => (dilWeight a i * dilWeight a j / a ^ 2) • f (dil a X) i j

/-- Transformation for the Einstein density. -/
def penDen [SMul K A] (a : K) (f : K4 → Matrix (Fin 4) (Fin 4) A)
    (X : K4) : Matrix (Fin 4) (Fin 4) A :=
  Matrix.of fun i j => (a ^ 4 / (dilWeight a i * dilWeight a j)) • f (dil a X) i j

/-- Frequency dilation (see `dil`). -/
def Label.pen (a : K) (l : Label) : Label :=
  ((a * l.1.1, a ^ 2 * l.1.2), l.2)

/-! ## Background -/

/-- Rest metric for linearization; `lam` is the cosmological term added
to the Einstein tensor. -/
@[ext]
structure Rest where
  lam : K
  g : Metric

namespace Rest

/-- Regular, stationary, negative determinant of valuation zero.
Neither Gaussian gauge nor reversal nor vacuum is required. -/
structure Valid (G : Rest) : Prop where
  reg : Reg G.g
  still : Still G.g
  sym : SymF G.g
  neg : ∀ X, (G.g X).det < 0
  det : ∀ X, ExactPrice 0 (G.g X).det

variable (G : Rest)

/-- Gaussian gauge (specified by `x` row for a symmetric field). -/
def Gaussian : Prop :=
  ∀ X j, G.g X 2 j = if j = 2 then 1 else 0

/-- Reversible metric. -/
def Reversible : Prop :=
  revF G.g = G.g

/-- Vacuum at a point. -/
def Vacuum (X : K4) : Prop :=
  EE.Spot.einstein G.lam G.g X = 0

/-- Complex metric. -/
def gc : MF :=
  fun X => (G.g X).map (algebraMap K KC)

/-- Complex volume. -/
def mu (X : K4) : KC :=
  (EE.Spot.vol G.g X : K)

/-- Linearized density on actual fields. -/
def L (f : MF) : MF :=
  EE.Spot.linDensity (G.lam : KC) G.mu G.gc f

/-- Penrose transformation. -/
def pen (a : K) : Rest :=
  ⟨a ^ 2 * G.lam, dilate a G.g⟩

end Rest

/-! ## Station pilot -/

/-- The jets needed to dilate toward a given plane. Only stated at
the zero section (the background is stationary). -/
structure PlaneJet (p : Plane) (r : ℝ) (g : Metric) : Prop where
  yy (s : K) : Price r (g (section4 0 s) 0 0 - p.A s ^ 2)
  us (s : K) : Price r (g (section4 0 s) 1 3 - 1)
  ys (s : K) : Price r (g (section4 0 s) 0 3)
  d_ys (s : K) : Price r (EE.Spot.dm g (section4 0 s) 2 0 3 - p.B s)
  ss (s : K) : Price r (g (section4 0 s) 3 3)
  d_ss (s : K) : Price r (EE.Spot.dm g (section4 0 s) 2 3 3)
  dd_ss (s : K) : Price r (EE.Spot.ddm g (section4 0 s) 2 2 3 3 - 2 * p.C s)

/-- Station pilot, given in **unscaled** coordinates. The width
parameter `w` is a geometry cost and `a` the price of the scaling
parameter. Vacuum on a suitable region, reversibility, and
transversality are imposed separately where needed. -/
structure Pilot (p : Plane) (w a : ℝ) (G : Rest) : Prop where
  valid : G.Valid
  gaussian : G.Gaussian
  uniform : UniformZ w G.g
  g_price : Price 0 G.g
  lam_price : Price 0 G.lam
  contact : PlaneJet p (4 * a) G.g

/-- Elliptic in the meridian: positive valuation-unit angular
component in the inverse metric. -/
structure Rest.Transverse (G : Rest) : Prop where
  pos (X : K4) : 0 < (G.g X)⁻¹ 3 3
  unit (X : K4) : ExactPrice 0 ((G.g X)⁻¹ 3 3)

/-- Plane background. -/
def Plane.rest (p : Plane) : Rest := ⟨0, p.metric⟩

/-! ## Spectral voices -/

/-- Spin (±1), level and harmonic key. The key includes the twist. -/
abbrev Voice := K × K × K

namespace Voice

abbrev spin (i : Voice) := i.1
abbrev level (i : Voice) := i.2.1
abbrev key (i : Voice) := i.2.2

/-- Voice index in the Floquet spectrum. -/
structure Valid (l : Label) (i : Voice) : Prop where
  spin : i.spin = 1 ∨ i.spin = -1
  int : IntK i.level
  nonneg : 0 ≤ i.level
  twist : IntK (i.key - l.2)

/-- Countervoice (negative label). -/
def opp (i : Voice) : Voice :=
  (-i.spin, i.level, -i.key)

end Voice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
