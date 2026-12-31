module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint

/-!
# G iteration: checkpoint conditions at a zoom

At the beginning of each stage we have a seed and some further fields,
witnessing the smallness of an *effective* error. To be included are
not just the fields and residuals at the slow pace, but also single
fast waves and their quadratic conjugate interactions.

* These are **pending waves**: we have to account for their quadratic
  effects in advance. This cache is not extensive: we don't have to
  record responses in general nonlinear sectors.
* We test the linear equation on each leg of each wave and the current
  equation including its conjugate corrections as source.
* At the wall, on a thin collar (still very wide compared with wavelength),
  we have additional tests using the Yang-Mills wave system.
  There are also some mixed leg interactions there, important due to
  collapse to a single phase at the wall.
* We have the conditions in a weaker form (`strong := false`) at the
  beginning of a stage; we want them in a stronger form just before
  handing off to the next stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Ultra AxK
open scoped Matrix
open scoped FastInstances

/-! ## Wall wave recipes -/

variable [Zoom]

/-- Signed remainder modulo p (choice at the endpoints doesn't matter). -/
def remainder (p x : K) : K :=
  x - K.floor (x / p + 1/2) * p

/-- 1 on |x| ≤ 1/4, zero on |x| ≥ 2/5. -/
def smallBump (x : K) : K :=
  K.smoothTransition (2 - 16*x^2)

/-- Periodic extension of the offset of q from the nearby center. -/
def Ticks.u (b : Ticks K) (q : K) : K :=
  let x := remainder b.step (q - b.start)
  x * smallBump x

def Ticks.window (b : Ticks K) (j q : K) : K :=
  smallBump (remainder b.period (q - b.center j) / b.pitch)

/-- Polarization times window. -/
def Booth.silk (b : Booth K) (s : WSlot K) (i : Fin 3) (x : KV 4) : Sq 3 K :=
  let v := ksp (rot (b.yaw * x 0 / b.lam) (ktx 0 (s.pol i)))
  b.window s.chord (b.qWall x) • Matrix.vecMulVec v v

def Booth.wallPhase (b : Booth K) (c : Catalyst K) (r : ℝ) (l : Label K)
    (x : KV 4) : K :=
  c.labelPhase r l (b.u (b.qWall x)) (b.yWall x)

/-- A monochromatic wall wave (one leaf, positive orientation,
one clock harmonic). We take this to be a **potential**, giving
the TT datum by `Wall.stress`.
Used only for its germ(s) at the wall. -/
def Booth.wavelet (b : Booth K) (c : Catalyst K) (r : ℝ) (k : ℕ) (l : Label K)
    (x : KV 4) : Potential KC :=
  (0, (c.labelWeight r k l * KC.wave (b.wallPhase c r l x)) •
    Tint.wash (b.silk l.slot l.leaf x))

/-! ## The additional fields -/

/-- Fields of the cache. Besides the soft Yang-Mills field we have
a phase per label and leg, and complex amplitudes. The first three
sets of amplitudes are linear responses. Finally we have the
quadratic mixed-leg conjugate interaction for Yang-Mills. -/
structure Cache (α β : Type) where
  soft : Col 4 α → Paint α
  phase : Label α → Col 4 α → Bool → α
  geom : Label α → Col 4 α → Bool → Sq 4 β
  light : Label α → TS α → Bool → β
  coat : Label α → Col 4 α → Bool → Paint β
  cross : Label α → Col 4 α → Paint β

namespace Cache

variable (w : Cache K KC)

def base (x : KV 4) : Paint K :=
  Drum.skew (w.soft x)

/-- Metric variation (including phase). -/
def dg (l : Label K) (i : Bool) (x : KV 4) : Sq 4 KC :=
  KC.wave (w.phase l x i) • evenM (w.geom l x i)

/-- Variation of the generating function itself. Homogeneity of these
variations isn't tested or enforced. -/
def da (b : Ticks K) (l : Label K) (i : Bool) (x : TS K) : KC :=
  KC.wave (w.phase l (b.seat x) i) * w.light l x i

def leg (l : Label K) (i : Bool) (x : KV 4) : Paint KC :=
  KC.wave (w.phase l x i) • Drum.skew (w.coat l x i)

def mixed (l : Label K) (x : KV 4) : Paint KC :=
  KC.wave (w.phase l x true - w.phase l x false) • Drum.skew (w.cross l x)

end Cache

/-! ## Residual formulas -/

/-- Add the quadratic conjugate corrections, in directions d.
Equivalently (for smooth data) add the sum of
`var2 f x (d l i) (Tint.bar (d l i))` (real parts). -/
def prepaid {A B Z : Type} [Add A] [SMul K A] [Tint Z A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (μ : MeasureZ (Label K)) (f : A → B) (x : A)
    (d : Label K → Bool → Z) : B :=
  let h v := difZ (fun y => difZ f y v) x v
  f x + ∫ᶻ l, ∑ i : Bool, (h (Tint.re (d l i)) + h (Tint.im (d l i))) ∂μ

namespace Cache

variable (w : Cache K KC) (s : Seed K) (c : Catalyst K)

/-- Einstein linear residual. -/
def einLeg (l : Label K) (i : Bool) (x : KV 4) : Sq 4 KC :=
  var1 (fun g => WAction.B omega g x) s.g (w.dg l i)

def einMean (x : KV 4) : Sq 4 K :=
  prepaid (c.labels s.beats) (fun g => WAction.B omega g x) s.g w.dg

def optLeg (l : Label K) (i : Bool) (x : TS K) : KC :=
  var1 (fun v => s.kl v.1 v.2 s.hi x) (s.g, s.a) (w.dg l i, w.da s.toTicks l i)

def optMean (x : TS K) : K :=
  prepaid (c.labels s.beats) (fun v => s.kl v.1 v.2 s.hi x) (s.g, s.a)
    (fun l i => (w.dg l i, w.da s.toTicks l i))

/-- Matching metric to Yang-Mills. -/
def fitLeg (l : Label K) (i : Bool) (x : KV 4) : Sq 4 KC :=
  var1 (fun A => s.drum.fabric A x) w.base (w.leg l i) - w.dg l i x

def fitMean (x : KV 4) : Sq 4 K :=
  prepaid (c.labels s.beats) (fun A => s.drum.fabric A x) w.base w.leg - s.g x

/-- Yang-Mills. -/
def waveLeg (l : Label K) (i : Bool) (x : KV 4) : Paint KC :=
  var1 (fun A => s.drum.wave s.ink A x) w.base (w.leg l i)

def waveMixed (l : Label K) (x : KV 4) : Paint KC :=
  let f A := s.drum.wave s.ink A x
  var1 f w.base (w.mixed l) + var2 f w.base (w.leg l true) (Tint.bar (w.leg l false))

def waveMean (x : KV 4) : Paint K :=
  prepaid (c.labels s.beats) (fun A => s.drum.wave s.ink A x) w.base w.leg

/-- Wall Cauchy trace. -/
def traceZ {B : Type} [Sub B] [SMul K B] [Prices B]
    (A : KV 4 → B) (x : KV 4) : B × B :=
  (A x, difZ A x (-dr x))

/-- Cauchy residual of the first variation (collapse both legs). -/
def collapse (r : ℝ) (k : ℕ) (l : Label K) (x : KV 4) : Paint KC × Paint KC :=
  traceZ (w.leg l true) x + traceZ (w.leg l false) x -
    (0, tint (fun f => s.drum.initial 0 f x) (s.wavelet c r k l))

/-- Effective Cauchy residual. We have to add in the mixed-leg terms
from the collapse to the wall. -/
def collapseMean (x : KV 4) : Paint K × Paint K :=
  let extra := ∫ᶻ l, Tint.re (traceZ (w.mixed l) x) ∂(c.labels s.beats)
  traceZ w.base x + (2 : K) • extra - (0, s.drum.initial s.charge s.pot x)

def dphase (l : Label K) (i : Bool) (x : KV 4) : KV 4 :=
  fun j => difZ (fun y => w.phase l y i) x (Pi.single j 1)

/-- Errors in identification of the phase gradient:
close to nominal leg covector times frequency, and null up to
error small compared with frequency. -/
def phaseError (r : ℝ) (l : Label K) (i : Bool) (x : KV 4) : KV 4 × K :=
  let k := w.dphase l i x
  (k - c.labelHz r l • s.pen.dq i x, k ⬝ᵥ ((s.g x)⁻¹ *ᵥ k))

def gauge (l : Label K) (i : Bool) (x : KV 4) : Col 4 KC :=
  w.dg l i x *ᵥ Tint.wash (s.T x)

end Cache

/-! ## Prices and windows -/

namespace Check

variable (strong : Bool) (r : ℝ)

def rate : ℝ := r * (bif strong then σG/2000 else σG/1000)

def softPrice : ℝ := r * (bif strong then -(σG/20000) else -(σG/10000))
def phasePrice : ℝ := r * (bif strong then -(105/100) else -(11/10))

variable (k : ℕ)

def wavePrice : ℝ := r * (k * (bif strong then 96/100 else 94/100))
def crossPrice : ℝ := 2 * wavePrice strong r k

def penPrice : ℝ := (r/HG) * (k * (bif strong then 36/100 else 3/10))
def coarse : ℝ := r * (k * (bif strong then 12/10 else 1))
def single : ℝ := r * (k * (bif strong then 27/10 else 26/10))
def mean : ℝ := r * (k * (bif strong then 308/100 else 304/100))

def phaseGain : ℝ := r * (bif strong then 2/10 else 1/10)

/-- Width used in the checkpoint tests. In a stage (`r=1`)
this is still much wider than the width we actually need
during the activations. -/
def width : K := mon (r * (σG/500))

def Collar : Set (KV 4) :=
  {x | |z x| ≤ (bif strong then 3 else 1) * width r}

def wide : K := bif strong then 9/10 else 8/10
def thin : K := bif strong then 55/100 else 6/10
def onset : K := bif strong then 1/100 else 2/100

end Check

/-- Where to test the optical equation. -/
def Booth.Rink (b : Booth K) (e : K) : Set (TS K) :=
  {x | x ∈ b.Band e ∧ b.seat x ∈ b.Lane e}

/-- Within a wave window, half-width parameter d. -/
def InWindow (b : Ticks K) (p : Pencil K) (j : K) (i : Bool) (d : K) (x : KV 4) :
    Prop :=
  b.Near j d (p.q i x)

def Seed.Here (s : Seed K) (l : Label K) : Bool → K → KV 4 → Prop :=
  InWindow s.toTicks s.pen l.slot.chord

/-! ## Global bounds on the cache -/

/-- Like `Stored` but for a family (we ask that the whole family lifts). -/
structure StoredOn {I A B R S J : Type} [Deck A] [Add A] [Sub A] [Prices A] [Prices B]
    [Arcs A] [Arcs B] [Reps I J] [Reps A R] [Reps B S]
    (D : Set I) (p r : ℝ) (period : A) (f : I → A → B) : Prop where
  price : ∀ i ∈ D, ∀ x, Price p (f i x)
  hol : ∀ i ∈ D, ∀ x, Hol (f i) (disc r x)
  tile : ∀ i ∈ D, Tiles period (f i)
  lift : LiftsOn (Function.uncurry f) (D ×ˢ Set.univ)

namespace Check

variable (strong : Bool) (s : Seed K) (e : K) (w : Cache K KC) (c : Catalyst K)
  (r : ℝ) (k : ℕ)

structure Bounds : Prop where
  soft : Stored (softPrice strong r) (rate strong r) s.spacePer w.soft
  phase : StoredOn (c.labels s.beats).set (phasePrice strong r) (rate strong r)
    s.spacePer w.phase
  geom : StoredOn (c.labels s.beats).set (wavePrice strong r k) (rate strong r)
    s.spacePer w.geom
  light : StoredOn (c.labels s.beats).set (wavePrice strong r k) (rate strong r)
    s.optPer w.light
  coat : StoredOn (c.labels s.beats).set (wavePrice strong r k) (rate strong r)
    s.spacePer w.coat
  cross : StoredOn (c.labels s.beats).set (crossPrice strong r k) (rate strong r)
    s.spacePer w.cross

/-! ## Tests -/

/-- Tests per label and leg. -/
structure Leg (l : Label K) (i : Bool) : Prop where
  phase : ∀ x ∈ s.Lane e ∪ Collar strong r, s.Here l i (wide strong) x →
    Price (phaseGain strong r - r) (w.phaseError s c r l i x)
  wall : ∀ x, z x = 0 → s.Here l i (wide strong) x →
    Price (phaseGain strong r) (w.phase l x i - s.wallPhase c r l x)
  ein : ∀ x ∈ s.Lane e, Price (single strong r k) (w.einLeg s l i x)
  gauge : ∀ x ∈ s.Lane e, onset strong ≤ z x →
    Price (single strong r k) (w.gauge s l i x)
  opt : ∀ x ∈ s.Rink e, Price (single strong r k) (w.optLeg s l i x)
  fit : ∀ x ∈ Collar strong r, Price (single strong r k) (w.fitLeg s l i x)
  wave : ∀ x ∈ Collar strong r, Price (single strong r k) (w.waveLeg s l i x)
  -- Support conditions
  g_off : ∀ x ∈ s.Lane e, (¬ s.Here l i (thin strong) x) →
    Price (single strong r k) (w.dg l i x)
  a_off : ∀ x ∈ s.Rink e, (¬ s.Here l i (thin strong) (s.seat x)) →
    Price (single strong r k) (w.da s.toTicks l i x)
  leg_off : ∀ x ∈ Collar strong r, (¬ s.Here l i (thin strong) x) →
    Price (single strong r k) (w.leg l i x)
  mixed_off : ∀ x ∈ Collar strong r, (¬ s.Here l i (thin strong) x) →
    Price (mean strong r k) (w.mixed l x)

/-- Tests per label. -/
structure Wave (l : Label K) : Prop where
  leg : ∀ i, Leg strong s e w c r k l i
  collapse : ∀ x, z x = 0 → Price (single strong r k) (w.collapse s c r k l x)
  mixed : ∀ x ∈ Collar strong r, Price (mean strong r k) (w.waveMixed s l x)

/-- Effective equations. -/
structure Mean : Prop where
  ein : ∀ x ∈ s.Lane e, Price (mean strong r k) (w.einMean s c x)
  opt : ∀ x ∈ s.Rink e, Price (mean strong r k) (w.optMean s c x)
  fit : ∀ x ∈ Collar strong r, Price (mean strong r k) (w.fitMean s c x)
  wave : ∀ x ∈ Collar strong r, Price (mean strong r k) (w.waveMean s c x)
  collapse : ∀ x, z x = 0 → Price (mean strong r k) (w.collapseMean s c x)

/-- The residuals which must vanish at the end. -/
structure Coarse : Prop where
  ein : ∀ x ∈ s.Lane e, Price (coarse strong r k) (s.ein x)
  opt : ∀ x ∈ s.Rink e, Price (coarse strong r k) (s.opt x)
  rim : ∀ x, z x = 0 → Price (coarse strong r k) (s.rim x)

/-- Our battery of checkpoint tests. -/
structure Tests : Prop where
  bounds : Bounds strong s w c r k
  pen : ScoreP s.toBooth s.g s.pen e
    (Price (penPrice strong r k)) (Price (penPrice strong r k))
  coarse : Coarse strong s e r k
  mean : Mean strong s e w c r k
  waves : ∀ l ∈ (c.labels s.beats).set, Wave strong s e w c r k l

end Check

/-! ## Denominator safety -/

namespace Seed

variable (s : Seed K)

def optMetric (x : TS K) : Sq 4 K :=
  let D := polarJac x.loc
  Dᵀ * s.g (s.seat x) * D

def optCos (x : TS K) : K :=
  K.cos ((x.2.1 + (gradTS s.a x).2.2) 2)

def discr (x : TS K) : K :=
  let u := (s.optMetric x)⁻¹
  let p := ktx 0 (x.2.2 + (gradTS s.a x).2.1)
  (u *ᵥ p) 0 ^ 2 - u 0 0 * (p ⬝ᵥ (u *ᵥ p))

structure OptSafe (δ : K) (x : TS K) : Prop where
  metric : δ ≤ |(s.optMetric x).det|
  inv : δ ≤ |(s.optMetric x)⁻¹ 0 0|
  cos : δ ≤ |s.optCos x|
  discr : δ ≤ s.discr x

end Seed

structure Check.Guard (s : Seed K) (e : K) (w : Cache K KC) (r : ℝ) : Prop where
  det : ∀ x ∈ s.Dom e, mon r ≤ |(s.g x).det|
  radius : ∀ x ∈ s.Dom e, ∀ i, mon r ≤ srad (s.pen.Q i x)
  fabric : ∀ x ∈ Check.Collar true r, mon r ≤ |(s.drum.fabric w.base x).det|
  opt : ∀ x ∈ s.Rink e, s.OptSafe (mon r) x

/-! ## Launch and continuation -/

structure Check.Output (s : Seed K) (e : K) (w : Cache K KC) (c : Catalyst K)
    (r : ℝ) (k : ℕ) : Prop where
  ready : s.Ready (Check.softPrice true r) (Check.rate true r)
  tests : Check.Tests true s e w c r k
  guard : Check.Guard s e w r

/-- Launch with scale r and height k. This includes the catalyst
being chosen as well as the strong checkpoint produced. -/
def Model.Starts (m : Model) (k : ℕ) (r : ℝ) : Prop :=
  ∃ raw : Hy (Catalyst ℝ), ∃ c : Catalyst K,
    Ev (raw.GoodR (freqR r)) ∧
    (∀ n, Ev (raw.FineR n (freqR r) m.rawTicks.slack)) ∧
    c.Fits raw ∧ c.Good r ∧
    ∃ s : Seed K, s.CloseTo m.seed (r * (k / (5 * HG))) ∧
    ∃ w : Cache K KC, Check.Output s (-1/4) w c r k

def Model.Prepared (m : Model) : Prop :=
  ∀ k₀, ∃ k : ℕ, k₀ ≤ k ∧ ∀ r₀, ∃ r, r₀ ≤ r ∧ m.Starts k r

/-- One step of continuation at a zoom. Given weak tests and catalyst
at current scale (and *any* catalyst at next scale), we should be
able to move to the next scale and the stronger tests. -/
def Stage.Advance (s : Stage) : Prop :=
  ∀ (w : Cache K KC) (c : Catalyst K), c.Good 1 → c.Sharp s.seed.slack →
    Check.Tests false s.seed s.e w c 1 s.k →
    ∀ (k' : ℕ), s.k ≤ k' → k' ≤ s.k + 1 →
    ∀ (c' : Catalyst K), c'.Good HG →
    ∃ s' : Seed K, s'.CloseTo s.seed (s.k / (5 * HG)) ∧
    ∃ w' : Cache K KC, Check.Output s' (s.e + s.slide) w' c' HG k'

end

open ZoomCalc

/-- The real iteration principle this interface allows. -/
class ArchiveTheory : Prop where
  iterate : ∀ [Zoom] (m : Model), m.Good → m.Prepared →
    Established m (fun s => s.Advance) → m.Final

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
