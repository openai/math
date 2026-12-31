module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Chance.Chance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveLabel

/-!
## At the terminal aperture

The seam after spreading out: a single strand at most visible, with an exact
calendar price per letter, angular and temporal deck periods, and stripped
amplitudes paid in shrinking windows prior to the D station.

The organization of waves inside this station. Everything is phrased
on frequency packets with a label inventory valid at the calculation point,
and both analytic and algebraic budgets. In products, two collisions of
letters in a short transaction may result in a full tag exchange: one
representative can be used to encode, another to do local physics. We set
up this exchange and the local meeting hypotheses for its validity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-- Single external (later also internal) meridional carrier, after resolving
axial frequency to actual Hz and time phase to physical/inherited mesh. Aperture
weights are carried along, leaving no discrete detector choice to frame geometry.
`space` is evaluated at pocket (depth, angle); `gate` at (computational time,
angle); `flag` at angle. -/
structure Front where
  freq : K
  tone : K
  space : K × K → K
  gate : K × K → K
  flag : K → K

namespace RoadRates

@[no_expose]
def price (x : K) : ℝ := Classical.epsilon fun p => ExactPrice p x

omit [Request] [Design] [Forecast] in
theorem exact_price {x : K} (h : x ≠ 0) : ExactPrice (price x) x :=
  Classical.epsilon_spec (exists_exact h)

end RoadRates

namespace Chance

variable (c : Chance)

/-- Relative closed standard-shadow order. -/
def fog (a b : K) : Prop := ∀ ε : ℝ, 0 < ε → a ≤ b + K.real ε * |b|

/-- The backward window in the echo arc. Comparisons use relative closed
standard shadows (`Fuzzy` in the door API). -/
def window : Set (KV 4) :=
  {u | fog (-1e-6 * c.emitFloor (u 3)) (u 2) ∧ fog (u 2) (2 * c.d.Ldiam)}

def box : Set (KV 4) :=
  {u | u ∈ c.window ∧ Price (c.ω * 0.270) (u 2)}

/-- Book radial strip estimates at the tapered width itself.
Only used with non-vanishing floor. -/
def floorPrice (U x Y : K) : ℝ :=
  RoadRates.price (max x (c.floor U Y))

theorem price_floorPrice {U x Y} (h : max x (c.floor U Y) ≠ 0) :
    ExactPrice (c.floorPrice U x Y) (max x (c.floor U Y)) :=
  RoadRates.exact_price h

/-- Geometric jets of a terminal carrier near the station. -/
abbrev flagFee := c.ω * 1e-13

/-- Buffer monad for aperture partition. -/
def gateBall (w : K × K) : Set (K × K) :=
  {z | Price (c.η / 2) (z.1 - w.1) ∧ Price c.flagFee (z.2 - w.2)}

def slot (a : KV 3) (u : KV 4) : K × K :=
  (c.b.pocket u 0 + a 0, u 3)

end Chance

namespace Front

variable (f : Front) (c : Chance)

def phase (a : KV 3) (u : KV 4) : K :=
  f.tone * (c.b.pocket u 0 + a 0) + f.freq * (c.b.pocket u 1 + a 1) + f.space (u 2, u 3)

def tempo : K := f.tone * c.b.pocketUnit * c.b.red

def pitch : K := (f.freq * c.b.pocketUnit / 3) / f.tempo c

def cone (u : KV 4) : KV 4 := fun i =>
  difZ (f.phase c 0) u (Pi.single i 1) / f.tempo c

def vector (u : KV 4) : KV 4 :=
  (c.b.gPocket u)⁻¹ *ᵥ f.cone c u

def Inner (z : K × K) : Prop := ∀ w ∈ c.gateBall z, f.gate w = 1

def Outer (z : K × K) : Prop := ∃ w ∈ c.gateBall z, f.gate w ≠ 0

def Footprint (z : K × K) : Prop :=
  Price c.flagFee z.1 ∧ ∃ y, f.flag y ≠ 0 ∧ Price c.flagFee (z.2 - y)

structure RayAt (u : KV 4) : Prop where
  transverse : ExactPrice c.db (f.vector c u 2)
  direction : f.vector c u 3 < -0.9
  defect : Price (-0.001 * c.ω) (f.tempo c * (f.cone c u ⬝ᵥ f.vector c u))

structure Sound : Prop where
  freq_pos : 0 < f.freq
  freq_int : IntK (f.freq / c.mz)
  tone_pos : 0 < f.tone
  tone_int : IntK (f.tone / c.y.time.inherited)
  pitch : ExactPrice (0.4 * c.db) (f.pitch c)
  gate_price (z) : Price 0 (f.gate z)
  gate_hol (t y) : Hol f.gate (disc (c.η / 4) t ×ˢ disc c.flagFee y)
  gate_deck {v w} : Turn (c.y.time.inherited * v) → Turn w →
    ∀ z, f.gate (z + (v, c.b.a * w)) = f.gate z
  flag_price (y) : Price 0 (f.flag y)
  flag_hol (y) : Hol f.flag (disc c.flagFee y)
  flag_deck {w} : Turn w → ∀ y, f.flag (y + c.b.a * w) = f.flag y
  marked {z} : f.Outer c z → f.flag z.2 = 1
  aperture {z} : f.Footprint c z → c.d.Ap c.b 520 z.2
  space_hol {z} : f.Footprint c z → Hol f.space (disc c.flagFee z)
  space_deck {w} : Turn w → ∀ z, f.space (z + (0, c.b.a * w)) = f.space z
  ray {u : KV 4} : f.Footprint c (u 2, u 3) → f.RayAt c u

end Front

/-- External carriers of the sweep. -/
structure Choir where
  Voice : Tablet
  front : Voice → Front

namespace Choir

variable (s : Choir)

structure Liftable : Prop where
  freq : Lifts fun i => (s.front i).freq
  tone : Lifts fun i => (s.front i).tone
  gate : Lifts fun x : s.Voice × _ => (s.front x.1).gate x.2
  flag : Lifts fun x : s.Voice × _ => (s.front x.1).flag x.2
  space : Lifts fun x : s.Voice × _ => (s.front x.1).space x.2

variable (c : Chance)

structure Sound : Prop extends s.Liftable where
  valid (i) : (s.front i).Sound c
  solo {i j z} : (s.front i).Outer c z → (s.front j).Outer c z → i = j

structure Ratio (x a b : K) : Prop where
  int_a : IntK a
  int_b : IntK b
  pos_a : 0 < a
  pos_b : 0 < b
  height_a : Price (-c.η) a
  height_b : Price (-c.η) b
  approx : Price (-c.η) (b * (x / c.mz) - a * c.G)

/-- External arithmetic. `hole`: space reserved for internal wires and detuners. -/
structure External : Prop extends s.Sound c where
  card : Price (-c.η) (tabCard s.Voice)
  ratios : ∃ a b : s.Voice → K, Lifts a ∧ Lifts b ∧
    ∀ i, Ratio c (s.front i).freq (a i) (b i)
  comparable (i) : (s.front i).freq / c.mz / c.G ∈ Set.Icc (1 / 10) 10
  unique {i j} {n m : ℤ} :
    n.natAbs ≤ c.m.v 241.5 → m.natAbs ≤ c.m.v 241.5 → n ≠ 0 →
    n * (s.front i).freq = m * (s.front j).freq → i = j
  hole : ∃ y : K, c.d.Ap c.b 525 y ∧
    ∀ z, Price (c.η / 2) (z - y) → ∀ i, (s.front i).flag z = 0

end Choir

/-- Unequal-radius box used by the station. -/
structure ApertWidth where
  sky : ℝ
  tz : ℝ
  radial : ℝ
  angular : ℝ

def ApertWidth.cart (w : ApertWidth) (u : KV 4) : Set (KV 4) :=
  {v | v 0 ∈ disc w.tz (u 0) ∧ v 1 ∈ disc w.tz (u 1) ∧
    v 2 ∈ disc w.radial (u 2) ∧ v 3 ∈ disc w.angular (u 3)}

def ApertWidth.slab (w : ApertWidth) (a : KV 3) (u : KV 4) : Set (KV 3 × KV 4) :=
  disc w.sky a ×ˢ w.cart u

/-- Axial passive Fourier projection (includes the character itself). -/
def axial (f : KV 3 × KV 4 → KC) (k : K) (x : KV 3 × KV 4) : KC :=
  fourierCoeffZ (fun t : K => f (x.1 + Pi.single 1 (2 * K.pi * t), x.2)) k

namespace Chance

variable (c : Chance)

def entryWidth (u : KV 4) : ApertWidth where
  sky := c.η
  tz := 2 * c.η
  radial := c.floorPrice c.boxEnd (u 2) (u 3) + c.zeta
  angular := c.η

/-- The passive slow translation can be recovered even as far back as the
crown of a long echo. -/
def Back (f : KV 3 × KV 4 → KC) : Prop :=
  ∀ u ∈ c.window, ∀ a : KV 3,
    Hol (fun v : K => f (a + Pi.single 2 v, c.b.pocketChart u)) (disc c.η 0)

def envelope (f : KV 3 × KV 4 → KC) (g : Front) (n : ℤ) (z : KV 3 × KV 4) : KC :=
  KC.phase (-((n : K) * g.phase c z.1 z.2)) *
  axial f (n * g.freq) (z.1, c.b.pocketChart z.2)

end Chance

namespace Choir

variable (s : Choir) (c : Chance)

/-- Through the pocket `box` only external letters, with harmonic bound `d`,
can survive the crossing.

We state envelope bounds for every strand in the inventory, even an
inactive one, and include the empty label separately. (For example,
the inventory itself might be empty.)
-/
structure Ingress (d : ℕ) (f : KV 3 × KV 4 → KC) : Prop where
  back : c.Back f
  period {u} : u ∈ c.box → ∀ {s : KV 3}, Turn (s 1) →
    Round c.y.time.inherited c.y.time.slow (s 2) (s 0) →
    ∀ a, f (a + s, c.b.pocketChart u) = f (a, c.b.pocketChart u)
  spectrum {u a k} : u ∈ c.box → IntK k → k ≠ 0 →
    axial f k (a, c.b.pocketChart u) ≠ 0 →
    ∃ i, (s.front i).Inner c (c.slot a u) ∧
      ∃ n : ℤ, n.natAbs ≤ d ∧ k = n * (s.front i).freq
  empty {u} : u ∈ c.box → ∀ a,
    Hol (fun z => axial f 0 (z.1, c.b.pocketChart z.2)) ((c.entryWidth u).slab a u)
  stripped {n : ℤ} : n.natAbs ≤ c.m.v 241.5 →
    ∀ u ∈ c.box, ∀ a i, Hol (c.envelope f (s.front i) n) ((c.entryWidth u).slab a u)

def Paid (f : KV 3 × KV 4 → KC) : Prop :=
  ∀ (n : ℤ), n.natAbs ≤ c.m.v 241.35 → n ≠ 0 →
  ∀ u ∈ c.box, ∀ a i, Price (c.f * c.m.v 233 * n.natAbs)
    (axial f (n * (s.front i).freq) (a, c.b.pocketChart u))

end Choir

/-! ## Emission labels in a station layout -/

/-- Chirps need no amplitude flag; their apertures depend on their
type. D beams use tubes instead, and primaries use halos. Chirps are
in radians and temporal frequencies are in computational coordinates
(as for external carriers). -/
structure Chirp where
  freq : K
  tone : K
  space : K × K → K

def Front.chirp (f : Front) : Chirp where
  freq := f.freq
  tone := f.tone
  space := f.space

def Chirp.phase (p : Chirp) (c : Chance) (a : KV 3) (u : KV 4) : K :=
  p.tone * (c.b.pocket u 0 + a 0) + p.freq * (c.b.pocket u 1 + a 1) + p.space (u 2, u 3)

def Chirp.tempo (p : Chirp) (c : Chance) : K := p.tone * c.b.pocketUnit * c.b.red

theorem Front.chirp_phase (f : Front) (c : Chance) :
    f.chirp.phase c = f.phase c := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Half-belts: wire (inner, larger depth) and gate (outer).
The common internal trace cut is exactly the `center`. -/
inductive HalfBelt
  | wire
  | gate
  deriving DecidableEq, Fintype

structure Road where
  c : Chance
  r : Register
  pay : Payee r
  key : StampKey r
  Stop : Tablet
  center : K
  xSlot : Stop → K
  home : r.Glider → Stop
  d : r.Leaf → Chirp
  e : r.Carrier → Front
  g : r.Glider → Chirp
  /-- D angular launch section, in pocket units. -/
  start : r.Leaf → K
  tube : r.Leaf → ℕ → K × K → Prop
  /-- Number of primaries to charge on an E carrier in each half-belt. -/
  toll : HalfBelt → r.Carrier → ℕ

namespace Road

variable (R : Road)

def orchestra : Choir := ⟨R.r.Carrier, R.e⟩

def ofChirp {B : Type} (f : Chirp → B) : Score R.r B :=
  ⟨fun l => f (R.d l), fun i => f (R.e i).chirp, fun j => f (R.g j)⟩

def freqS := R.ofChirp (·.freq)
def toneS := R.ofChirp (·.tone)
def tempoS := R.ofChirp (·.tempo R.c)
def phaseS (a : KV 3) (u : KV 4) := R.ofChirp (·.phase R.c a u)
def spaceS (z : K × K) := R.ofChirp (·.space z)

variable (ℓ : R.r.Label)

def freq : K := R.freqS.read ℓ
def tone : K := R.toneS.read ℓ
def tempo : K := R.tempoS.read ℓ

/-- Sum of the label phases, including Sky contribution but *not* passive
angle phase (which requires the stamp key). The passive phase is a very
slow part of the envelope. -/
def phase (a : KV 3) (u : KV 4) : K := (R.phaseS a u).read ℓ

def space (z : K × K) : K := (R.spaceS z).read ℓ

def chirp : Chirp := ⟨R.freq ℓ, R.tone ℓ, R.space ℓ⟩

def hash : K := R.key.hash R.pay ℓ

/-- Frequencies used for projection: axial (on Sky) and stamp. -/
def pairFreq : K × K := (R.freq ℓ, R.hash ℓ)

end Road

namespace RoadRates

/-- Emission margin. -/
abbrev κ : ℝ := 1e-7

/-- Turning depth exponent (D slope). -/
abbrev dExp := 0.2 - κ

/-- Halo exponent in Penrose variables (`X` of size up to `g ^ haloExp`). -/
abbrev haloExp := 0.1 + 0.51 * κ

end RoadRates

namespace Chance
variable (c : Chance)
open RoadRates

abbrev dWidth := dExp * c.ω
abbrev haloRate := haloExp * c.ω
abbrev dSlope : K := mon c.dWidth

def annFee := price c.b.a
abbrev haloWidth := 0.5 * c.ω - c.haloRate + c.annFee
abbrev beamWidth := 0.4 * c.ω
abbrev yCore := 2 * c.haloRate + c.annFee
abbrev loWidth := c.yCore + c.dWidth
abbrev glowWidth := 0.5 * c.ω + c.annFee
abbrev hiWidth := c.glowWidth + c.haloRate

abbrev spreadRate := (0.4 - 1.3 * κ) * c.ω
abbrev outletRate := (0.4 - 1.4 * κ) * c.ω
abbrev threshold := (0.4 - 1.5 * κ) * c.ω
abbrev gapRate := 0.41 * c.ω

def turnPrice (x₀ x : K) := price (max c.dSlope (x₀ - x).sqrt)
abbrev yWidth (x₀ x : K) := c.loWidth - c.turnPrice x₀ x

/-- Glider footprint. -/
def Halo (x₀ x : K) : Prop := Price c.haloWidth (x - x₀)

/-- Narrower than the halos; used at cuts (placed in gaps between halos). -/
def Gap (x₀ x : K) : Prop := Price c.gapRate (x - x₀)

/-- Seal switch location. -/
def Seal (x₀ x : K) : Prop := c.Gap (x₀ + mon c.beamWidth) x

def InHalf (x₀ : K) : HalfBelt → K → Prop
  | .wire, x => x₀ ≤ x ∨ c.Gap x₀ x
  | .gate, x => x ≤ x₀ ∨ c.Gap x₀ x

/-- Radial transverse region; larger widths prevail here. -/
def Transverse (x₀ x : K) : Prop :=
  x ≤ x₀ ∨ Price c.threshold (x - x₀)

end Chance

/-- Width regimes. Probing uses the narrower (cheaper) widths `glow`
for gliders. The same estimates in a detuner-only background. -/
inductive GaugeWidth
  | regular
  | glow
  deriving DecidableEq

namespace Chance
variable (c : Chance)

open Classical in
def normalWidth (x₀ : K) (w : GaugeWidth) (x : K) :=
  if c.Transverse x₀ x then
    match w with
    | .regular => c.hiWidth
    | .glow => c.glowWidth
  else c.loWidth

def width (x₀ : K) (w : GaugeWidth) (x y : K) : ApertWidth where
  sky := c.η
  tz := 2 * c.η
  radial := max (c.normalWidth x₀ w x) (c.floorPrice c.boxEnd x y + c.zeta)
  angular := c.yWidth x₀ x

/-- Catalogue cost limits. -/
abbrev wall := c.m.v 241.48

end Chance

namespace Road
variable (R : Road)

def width (w : GaugeWidth) (u : KV 4) := R.c.width R.center w (u 2) (u 3)

/-- The internal cut is `center`. The common outlet after all payments
is this more exterior cut. -/
def outlet : K := R.center - mon R.c.outletRate

def InHalf := R.c.InHalf R.center

def Quiet (x : K) : Prop := R.c.InHalf R.outlet .gate x

/-- Local active-label envelope inventory. `n` controls D tube margins as
well as word size. It pays nothing about ages, quiet dormancy or charge. -/
structure LiveAt (n : ℕ) (ℓ : R.r.Label) (t x y : K) : Prop extends
    R.pay.Allowed n ℓ where
  inner {i} : (R.pay.code ℓ).E i ≠ 0 → (R.e i).Inner R.c (t, y)
  outer {i} : ℓ.E i ≠ 0 → (R.e i).Outer R.c (t, y)
  tube {l} : ℓ.D l ≠ 0 → R.tube l n (x, y)
  coupon {l i} : ℓ.D l ≠ 0 → R.pay.coupon l.1 i ≠ 0 → (R.e i).Outer R.c (t, y)
  halo {j} : ℓ.G j ≠ 0 → R.c.Halo (R.xSlot (R.home j)) x

abbrev Active (n : ℕ) (ℓ : R.r.Label) (a : KV 3) (u : KV 4) : Prop :=
  R.LiveAt n ℓ (R.c.slot a u).1 (u 2) (u 3)

/-- Half-belt charge: one per glider, a toll per E,
nothing per D. Only balances payments **in** that half-belt. -/
def loadS (s : HalfBelt) : Score R.r ℤ where
  d := 0
  e i := ↑(R.toll s i)
  g := 1

def load (s : HalfBelt) : R.r.Label → ℤ := (R.loadS s).read

/-- Dormancy needed even beyond Ward costs. No external E letters after
the common cut; none at all after the outlet. This is on the physical
representative, not extended counts: a traveling D mark persists. -/
structure Dorm (ℓ : R.r.Label) (x : K) : Prop where
  mid : R.InHalf .gate x → ∀ i, ℓ.E i ≠ 0 → R.pay.internal i
  out : R.Quiet x → ℓ.E = 0

/-- Finer spectrum budget. The overlap of half-belts asks for both
loads and an extra bound on trace count. This is possible since the
internal-cut seals are placed outside the overlap. -/
structure Pays (e b trace : ℕ) (ℓ : R.r.Label) (x : K) : Prop extends R.Dorm ℓ x where
  letters : (R.pay.code ℓ).E.len ≤ e
  load {s} : R.InHalf s x → (R.load s ℓ).natAbs ≤ b
  gap : R.c.Gap R.center x → ℓ.E.len ≤ trace

end Road

namespace Road
variable (R : Road)

/-- θ explicitly out front to simplify probes (the envelope does not
move rapidly in θ as a result of choosing a long passive period). -/
abbrev Point := K × KV 3 × KV 4
abbrev Song := Point → KC

/-- Shift of the axial and passive angles (torus shift). -/
def scroll (z : Point) (t : K × K) : Point :=
  (z.1 + R.key.period * t.2, z.2.1 + Pi.single 1 (2 * K.pi * t.1), z.2.2)

/-- Shifted Fourier coefficient (includes the character). Γ here is a
pair of frequencies; the field argument remains in Cartesian coordinates. -/
def mode (f : Song) (Γ : K × K) : Song :=
  fun z => fourierCoeffZ (fun t => f (R.scroll z t)) Γ

def proj (f : Song) (ℓ : R.r.Label) : Song := R.mode f (R.pairFreq ℓ)

def point (θ : K) (a : KV 3) (u : KV 4) : Point := (θ, a, R.c.b.pocketChart u)

def env (f : Song) (ℓ : R.r.Label) (θ : K) : KV 3 × KV 4 → KC :=
  fun z => KC.phase (-R.phase ℓ z.1 z.2) * R.proj f ℓ (R.point θ z.1 z.2)

/-- Temporal and axial period steps. Uses the *inherited* time mesh. -/
def Deck (s : KV 3) : Prop :=
  Turn (s 1) ∧ Round R.c.y.time.inherited R.c.y.time.slow (s 2) (s 0)

/-- Main packet spectrum and widths through the station box.
Widths are asked through all reserved catalogue labels, even
if the queried budget is smaller. -/
structure Sings (n : ℕ) (f : Song) : Prop where
  period {u} : u ∈ R.c.box → ∀ θ a t, CartInt t →
    f (R.scroll (R.point θ a u) t) = f (R.point θ a u)
  spectrum {u θ a Γ} : u ∈ R.c.box → CartInt Γ → R.mode f Γ (R.point θ a u) ≠ 0 →
    ∃ ℓ, R.Active n ℓ a u ∧ R.pairFreq ℓ = Γ
  hol {ℓ u} : R.pay.Allowed R.c.wall ℓ → u ∈ R.c.box → ∀ θ a,
    Hol (R.env f ℓ θ) ((R.width .regular u).slab a u)
  deck {ℓ u s} : R.pay.Allowed R.c.wall ℓ → u ∈ R.c.box → R.Deck s → ∀ θ a,
    R.env f ℓ θ (a + s, u) = R.env f ℓ θ (a, u)

/-- Further pointwise restrictions on labels in the packet. -/
def Extra (P : R.r.Label → KV 3 → KV 4 → Prop) (f : Song) : Prop :=
  ∀ ⦃ℓ u θ a⦄, R.pay.Allowed R.c.wall ℓ → u ∈ R.c.box →
    R.proj f ℓ (R.point θ a u) ≠ 0 → P ℓ a u

end Road

/-! ## Hard-lane envelopes

With Carter angles passive and actual Wind equivariance, we can
reduce to equations in pocket units on translation eigenspaces.
Here are the domain and width conventions. -/

namespace Spool

/-- (computational time, v). -/
abbrev Pair := K × K

/-- (pair, depth, angle). -/
abbrev Place := Pair × K × K

/-- (pair, depth or angle) on a fixed section. -/
abbrev Slice := Pair × K

end Spool

namespace Chance
variable (c : Chance)
open Spool

def place (a : KV 3) (u : KV 4) : Place :=
  ((c.b.pocket u 0 + a 0, a 2), u 2, u 3)

def Loop (p : Pair) : Prop := Round c.y.time.inherited c.y.time.slow p.2 p.1

def DeckY (y : K) : Prop := ∃ t, Turn t ∧ y = c.b.a * t

abbrev bedTop := mon (c.ω * 0.272)

/-- Hard-lane depth interval. Does not shrink with the tapered floor:
negative depths will only be needed on the full-floor aperture. -/
def Bed (x : K) : Prop := fog (-1e-8 * c.boxEnd) x ∧ fog x c.bedTop

/-- Depths through which tests are imposed. -/
def FrontRow (x : K) : Prop := fog (-0.5e-8 * c.boxEnd) x

end Chance

namespace Road
variable (R : Road)
open Spool

def hood (w : GaugeWidth) (z : Place) : Set Place :=
  disc R.c.η z.1 ×ˢ
    (disc (R.c.normalWidth R.center w z.2.1) z.2.1 ×ˢ
      disc (R.c.yWidth R.center z.2.1) z.2.2)

/-- Hard-lane envelopes in the pocket chart. -/
structure LaneAt {V : Type} [Zero V] [Arcs V]
    (n : ℕ) (ℓ : R.r.Label) (w : GaugeWidth) (f : Place → V) : Prop where
  bed {p x y} : f (p, x, y) ≠ 0 → R.c.Bed x
  live {p x y} : f (p, x, y) ≠ 0 → R.LiveAt n ℓ p.1 x y
  hol {z} : R.c.Bed z.2.1 → Hol f (R.hood w z)
  period {q y} : R.c.Loop q → R.c.DeckY y → ∀ z, f (z + (q, 0, y)) = f z

/-- Regularity for traces or switches of a nonempty harmonic of an E carrier.
At a cut, only the width at the station core is relevant, and the aperture
takes the only slot where such a harmonic can live by itself. -/
structure TraceAt {V : Type} [Zero V] [Arcs V]
    (i : R.r.Carrier) (f : Slice → V) : Prop where
  inner {p y} : f (p, y) ≠ 0 → (R.e i).Inner R.c (p.1, y)
  hol (p y) : Hol f (disc R.c.η p ×ˢ disc R.c.yCore y)
  period {q y} : R.c.Loop q → R.c.DeckY y → ∀ z, f (z + (q, y)) = f z

/-- D-beam launch envelope near turn. Only temporal/slow periods are needed
since `R.start l` already fixes a pocket angular representative. -/
structure LaunchAt {V : Type} [Zero V] [Arcs V]
    (n : ℕ) (l : R.r.Leaf) (f : Slice → V) : Prop where
  bed {p x} : f (p, x) ≠ 0 → R.c.Bed x
  live {p x} : f (p, x) ≠ 0 → R.LiveAt n (.beam l 1) p.1 x (R.start l)
  hol (p x) : Hol f (disc R.c.η p ×ˢ disc R.c.loWidth x)
  period {q} : R.c.Loop q → ∀ z, f (z + (q, 0)) = f z

end Road

theorem Chance.self_gateBall (c : Chance) (z : K × K) : z ∈ c.gateBall z :=
  ⟨by rw [sub_self]; exact Price.zero, by rw [sub_self]; exact Price.zero⟩

theorem Front.Inner.outer {f : Front} {c : Chance} {z} (h : f.Inner c z) : f.Outer c z :=
  ⟨_, c.self_gateBall _, (h z (c.self_gateBall _)).trans_ne one_ne_zero⟩

/-! ## Meeting algebra -/

namespace Road
variable (R : Road)

/-- D payment opportunity: at least two distinct leaves are present,
with individual tube margins adding up to `n`. -/
structure Meets (n : ℕ) (τ : R.r.Txn) (t x y : K) : Prop where
  coupon {i} : R.pay.coupon τ i ≠ 0 → (R.e i).Outer R.c (t, y)
  pair : ∃ a b : R.r.Legno, a ≠ b ∧ ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ m + k = n ∧
    R.tube (τ, a) m (x, y) ∧ R.tube (τ, b) k (x, y)

/-- Local meeting clearance. -/
structure Clears (n : ℕ) (τ : R.r.Txn) (x y : K) : Prop where
  tube (a) : R.tube (τ, a) n (x, y)
  halo {j} : R.pay.coin τ j ≠ 0 → R.c.Halo (R.xSlot (R.home j)) x
  mid : R.InHalf .gate x → ∀ i, R.pay.coupon τ i ≠ 0 → R.pay.internal i
  out : R.Quiet x → R.pay.coupon τ = 0
  gap : R.c.Gap R.center x → R.pay.coupon τ = 0
  neutral {s} : R.InHalf s x → R.load s (R.pay.change τ) = 0

/-- Word multiplication geometry at a point. -/
structure Braided (N : ℕ) (t x y : K) : Prop where
  solo {i j} : (R.e i).Outer R.c (t, y) → (R.e j).Outer R.c (t, y) → i = j
  mono {m n l} : n ≤ N → m ≤ n → R.tube l m (x, y) → R.tube l n (x, y)
  clears {n τ} : n ≤ N → R.Meets n τ t x y → R.Clears n τ x y

variable {R}
variable {ℓ ℓ' : R.r.Label} {N m n : ℕ} {t x y : K}

open Register J

namespace LiveAt

theorem pos (h : R.LiveAt n ℓ t x y) (h0 : ℓ ≠ 0) : 0 < n :=
  Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero ((R.pay.cost_eq_zero h.clear).not.mpr h0)) h.cost

theorem pos_D (h : R.LiveAt n ℓ t x y) {l} (hd : ℓ.D l ≠ 0) : 0 < n :=
  h.pos (by rintro rfl; exact hd rfl)

theorem zero : R.LiveAt n 0 t x y where
  toAllowed := .zero _
  inner := by simp
  outer := by simp
  tube := by simp
  coupon := by simp
  halo := by simp

theorem mono (h : R.LiveAt m ℓ t x y) (hb : R.Braided N t x y) (hn : n ≤ N) (le : m ≤ n) :
    R.LiveAt n ℓ t x y where
  toAllowed := h.toAllowed.mono le
  inner := h.inner
  outer := h.outer
  tube hd := hb.mono hn le (h.tube hd)
  coupon := h.coupon
  halo := h.halo

theorem neg (h : R.LiveAt n ℓ t x y) : R.LiveAt n (-ℓ) t x y where
  toAllowed := h.toAllowed.neg
  inner he := h.inner (by simpa using he)
  outer he := h.outer (by simpa using he)
  tube hd := h.tube (by simpa using hd)
  coupon hd := h.coupon (by simpa using hd)
  halo hg := h.halo (by simpa using hg)

theorem meets (h : R.LiveAt m ℓ t x y) (h' : R.LiveAt n ℓ' t x y)
    {τ} (hc : (ℓ + ℓ').color τ ≠ 0) : R.Meets (m + n) τ t x y := by
  obtain ⟨a, b, ne, ha, hb⟩ := Label.collision_add h.clear h'.clear hc
  exact ⟨fun hi => h.coupon ha hi,
    a, b, ne, m, n, h.pos_D ha, h'.pos_D hb, rfl, h.tube ha, h'.tube hb⟩

end LiveAt

omit [Request] [Design] [Forecast] [Zoom] in
private theorem either {i j : ℤ} (h : i + j ≠ 0) : i ≠ 0 ∨ j ≠ 0 :=
  or_iff_not_imp_left.mpr fun hi hj => h (by rw [not_not.mp hi, hj, add_zero])

omit [Request] [Design] [Forecast] [Zoom] in
private theorem support_dot {A B : Type} [AddCommGroup B] {w : Word A} {f : A → B}
    (h : w.dot f ≠ 0) : ∃ i, w i ≠ 0 ∧ f i ≠ 0 := by
  by_contra! h'
  exact h (Eq.trans
    (w.dot_congr (g := 0) fun i hi => h' i (Finsupp.mem_support_iff.mp hi)) w.dot_zero)

private theorem usesE {i} (he : (R.pay.see (ℓ + ℓ')).E i ≠ 0) :
    (ℓ.E i ≠ 0 ∨ ℓ'.E i ≠ 0) ∨ ∃ τ, (ℓ + ℓ').color τ ≠ 0 ∧ R.pay.coupon τ i ≠ 0 := by
  rw [Payee.see, Label.E_add, Label.E_add, R.pay.E_shift, Finsupp.add_apply, Finsupp.add_apply,
    Word.dot_apply] at he
  exact (either he).imp either support_dot

private theorem usesD {l} (hd : (R.pay.see (ℓ + ℓ')).D l ≠ 0) :
    (ℓ.D l ≠ 0 ∨ ℓ'.D l ≠ 0) ∨ (ℓ + ℓ').color l.1 ≠ 0 := by
  obtain ⟨τ, j⟩ := l
  rw [Payee.see, Label.D_add, Label.D_add, Finsupp.add_apply, Finsupp.add_apply,
    R.pay.D_shift] at hd
  exact (either hd).imp either neg_ne_zero.mp

theorem LiveAt.add (h : R.LiveAt m ℓ t x y) (h' : R.LiveAt n ℓ' t x y)
    (hb : R.Braided N t x y) (hn : m + n ≤ N) :
    R.LiveAt (m + n) (R.pay.see (ℓ + ℓ')) t x y := by
  have inner {i} (he : (R.pay.code (R.pay.see (ℓ + ℓ'))).E i ≠ 0) :
      (R.e i).Inner R.c (t, y) := by
    rw [R.pay.code_see, R.pay.code_add, Label.E_add, Finsupp.add_apply] at he
    exact (either he).elim h.inner h'.inner
  refine {
    clear := R.pay.clear_see _
    cost := (R.pay.cost_see _).trans_le
      ((R.pay.cost_add_le ℓ ℓ').trans (Nat.add_le_add h.cost h'.cost))
    unique := fun hi hj => hb.solo (inner hi).outer (inner hj).outer
    inner := inner
    outer := ?_
    tube := ?_
    coupon := ?_
    halo := ?_
  }
  · intro i he
    rcases usesE he with (hi|hi) | ⟨τ, hc, hi⟩
    · exact h.outer hi
    · exact h'.outer hi
    · exact (h.meets h' hc).coupon hi
  · intro l hd
    rcases usesD hd with (hd|hd) | hc
    · exact hb.mono hn (Nat.le_add_right ..) (h.tube hd)
    · exact hb.mono hn (Nat.le_add_left ..) (h'.tube hd)
    · exact (hb.clears hn (h.meets h' hc)).tube _
  · intro l i hd hi
    rcases usesD hd with (hd|hd) | hc
    · exact h.coupon hd hi
    · exact h'.coupon hd hi
    · exact (h.meets h' hc).coupon hi
  · intro j hg
    rw [Payee.see, Label.G_add, Label.G_add, R.pay.G_shift, Finsupp.add_apply, Finsupp.add_apply,
      Word.dot_apply] at hg
    rcases either hg with hg|hg
    · exact (either hg).elim h.halo h'.halo
    · obtain ⟨τ, hc, hj⟩ := support_dot hg
      exact (hb.clears hn (h.meets h' hc)).halo hj

/-- At an active meeting, any score balanced for every meeting opportunity
is additive under reading physical representatives. -/
theorem LiveAt.read_add (h : R.LiveAt m ℓ t x y) (h' : R.LiveAt n ℓ' t x y)
    {V : Type} [AddCommGroup V] (s : Score R.r V)
    (hs : ∀ τ, R.Meets (m + n) τ t x y → s.read (R.pay.change τ) = 0) :
    s.read (R.pay.see (ℓ + ℓ')) = s.read ℓ + s.read ℓ' := by
  rw [Payee.see, Score.read_add, Score.read_shift, ← Score.read_add, add_eq_left]
  by_contra ne
  obtain ⟨τ, hc, ht⟩ := support_dot ne
  exact ht (hs τ (h.meets h' hc))

theorem LiveAt.load_add (h : R.LiveAt m ℓ t x y) (h' : R.LiveAt n ℓ' t x y)
    (hb : R.Braided N t x y) (hn : m + n ≤ N) {s} (hx : R.InHalf s x) :
    R.load s (R.pay.see (ℓ + ℓ')) = R.load s ℓ + R.load s ℓ' :=
  h.read_add h' (R.loadS s) fun _ hm => (hb.clears hn hm).neutral hx

theorem LiveAt.E_add (h : R.LiveAt m ℓ t x y) (h' : R.LiveAt n ℓ' t x y)
    (he : ∀ τ, R.Meets (m + n) τ t x y → R.pay.coupon τ = 0) :
    (R.pay.see (ℓ + ℓ')).E = ℓ.E + ℓ'.E := by
  rw [Payee.see, Label.E_add, Label.E_add, Payee.E_shift, add_eq_left]
  by_contra ne
  obtain ⟨τ, hc, ht⟩ := support_dot ne
  exact ht (he τ (h.meets h' hc))

namespace Dorm

theorem zero : R.Dorm 0 x where
  mid := by simp
  out := by simp

theorem neg (h : R.Dorm ℓ x) : R.Dorm (-ℓ) x where
  mid hx i he := h.mid hx i (by simpa using he)
  out hx := by rw [Label.E_neg, h.out hx, neg_zero]

theorem add (hd : R.Dorm ℓ x) (hd' : R.Dorm ℓ' x)
    (h : R.LiveAt m ℓ t x y) (h' : R.LiveAt n ℓ' t x y)
    (hb : R.Braided N t x y) (hn : m + n ≤ N) :
    R.Dorm (R.pay.see (ℓ + ℓ')) x where
  mid hx i he := by
    rcases usesE he with (hi|hi) | ⟨τ, hc, hi⟩
    · exact hd.mid hx i hi
    · exact hd'.mid hx i hi
    · exact (hb.clears hn (h.meets h' hc)).mid hx i hi
  out hx := by
    rw [h.E_add h' (fun _ hm => (hb.clears hn hm).out hx), hd.out hx, hd'.out hx, add_zero]

end Dorm

namespace Pays
variable {e e' b b' k k' : ℕ}

theorem zero : R.Pays e b k 0 x where
  toDorm := .zero
  letters := by simp
  load := by simp [Road.load]
  gap := by simp

theorem neg (h : R.Pays e b k ℓ x) : R.Pays e b k (-ℓ) x where
  toDorm := h.toDorm.neg
  letters := by simpa using h.letters
  load hx := by simpa [Road.load] using h.load hx
  gap hx := by simpa using h.gap hx

theorem mono (h : R.Pays e b k ℓ x) (he : e ≤ e') (hb : b ≤ b') (hk : k ≤ k') :
    R.Pays e' b' k' ℓ x where
  toDorm := h.toDorm
  letters := h.letters.trans he
  load hx := (h.load hx).trans hb
  gap hx := (h.gap hx).trans hk

theorem add (hp : R.Pays e b k ℓ x) (hp' : R.Pays e' b' k' ℓ' x)
    (h : R.LiveAt m ℓ t x y) (h' : R.LiveAt n ℓ' t x y)
    (hb : R.Braided N t x y) (hn : m + n ≤ N) :
    R.Pays (e + e') (b + b') (k + k') (R.pay.see (ℓ + ℓ')) x where
  toDorm := hp.toDorm.add hp'.toDorm h h' hb hn
  letters := by
    rw [Payee.code_see, Payee.code_add, Label.E_add]
    exact (Word.len_add_le ..).trans (Nat.add_le_add hp.letters hp'.letters)
  load hx := by
    rw [h.load_add h' hb hn hx]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hp.load hx) (hp'.load hx))
  gap hx := by
    rw [h.E_add h' (fun _ hm => (hb.clears hn hm).gap hx)]
    exact (Word.len_add_le ..).trans (Nat.add_le_add (hp.gap hx) (hp'.gap hx))

end Pays

/-! ### Local finiteness -/

section

omit [Request] [Design] [Forecast] [Zoom]

theorem abs_le_len {A : Type} (w : Word A) (a : A) : (w a).natAbs ≤ w.len := by
  by_cases h : w a = 0
  · exact h ▸ Nat.zero_le _
  rw [Word.len_eq]
  exact Finset.single_le_sum (f := fun x => (w x).natAbs)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h)

theorem finite_words {A : Type} {s : Set A} (hs : s.Finite) (n : ℕ) :
    {w : Word A | w.len ≤ n ∧ ∀ a, w a ≠ 0 → a ∈ s}.Finite := by
  let : Finite s := hs
  refine Set.Finite.of_injOn (f := fun w a => w a.val) ?_ ?_
    (Set.Finite.pi' fun _ : s => Set.finite_Icc (-(n:ℤ)) (n:ℤ))
  · intro w hw a
    have : (w a).natAbs ≤ n := (abs_le_len w a).trans hw.1
    change -(n:ℤ) ≤ w a ∧ w a ≤ n
    omega
  · intro v hv w hw he
    apply Finsupp.ext
    intro a
    by_cases ha : a ∈ s
    · exact congrFun he ⟨a, ha⟩
    have z : v a = 0 := by_contra fun ne => ha (hv.2 a ne)
    exact z.trans (by_contra (fun ne => ha (hw.2 a ne))).symm

end

variable (R)

/-- Active aperture of a transaction. -/
def Heard (τ : R.r.Txn) (t y : K) : Prop :=
  ∀ i, R.pay.coupon τ i ≠ 0 → (R.e i).Outer R.c (t, y)

/-- Local finiteness asks. -/
structure Sparse (n : ℕ) (t x y : K) : Prop where
  leaves : {l | R.tube l n (x, y) ∧ R.Heard l.1 t y}.Finite
  gliders : {j | R.c.Halo (R.xSlot (R.home j)) x}.Finite

variable {R}

theorem finite_live {k} (hp : R.pay.Bounded k)
    (hb : R.Braided N t x y) (hs : R.Sparse n t x y) :
    {ℓ | R.LiveAt n ℓ t x y}.Finite := by
  have he : {i | (R.e i).Outer R.c (t, y)}.Finite :=
    Set.Subsingleton.finite (fun _ hi _ hj => hb.solo hi hj)
  let size := n * (k + 1)
  refine ((finite_words hs.leaves size).prod ((finite_words he size).prod
    (finite_words hs.gliders size))).subset ?_
  intro ℓ h
  change Register.Label _ at ℓ
  change R.LiveAt n ℓ t x y at h
  have hs : ℓ.size ≤ size := h.toAllowed.size hp
  exact ⟨⟨ℓ.size_D.trans hs, fun _ hd => ⟨h.tube hd, fun _ => h.coupon hd⟩⟩,
    ⟨ℓ.size_E.trans hs, fun _ => h.outer⟩, ℓ.size_G.trans hs, fun _ => h.halo⟩

/-! ### Pure letters -/

variable (l : R.r.Leaf) (i : R.r.Carrier) (j : R.r.Glider) (a : ℤ)

theorem code_note : R.pay.code (.note i a) = .note i a :=
  R.pay.code_of_D rfl

theorem allowed_note (ha : a.natAbs ≤ n) : R.pay.Allowed n (.note i a) where
  clear := Label.clear_note ..
  cost := (R.pay.cost_of_D rfl).trans_le ((Label.size_note i a).trans_le ha)
  unique := by
    intro i₁ i₂ h₁ h₂
    rw [code_note, Label.E_note] at h₁ h₂
    exact (Finsupp.single_apply_ne_zero.mp h₁).1.trans
      (Finsupp.single_apply_ne_zero.mp h₂).1.symm

theorem live_note (ha : a.natAbs ≤ n) (hi : (R.e i).Inner R.c (t, y)) :
    R.LiveAt n (.note i a) t x y where
  toAllowed := allowed_note i a ha
  inner he := by
    rw [code_note, Label.E_note] at he
    exact (Finsupp.single_apply_ne_zero.mp he).1 ▸ hi
  outer he := by rw [Label.E_note] at he; exact (Finsupp.single_apply_ne_zero.mp he).1 ▸ hi.outer
  tube := by simp
  coupon := by simp
  halo := by simp

theorem code_primary : R.pay.code (.primary j a) = .primary j a :=
  R.pay.code_of_D rfl

theorem allowed_primary (ha : a.natAbs ≤ n) : R.pay.Allowed n (.primary j a) where
  clear := Label.clear_primary ..
  cost := (R.pay.cost_of_D rfl).trans_le ((Label.size_primary j a).trans_le ha)
  unique := by simp [code_primary]

theorem live_primary (ha : a.natAbs ≤ n) (hj : R.c.Halo (R.xSlot (R.home j)) x) :
    R.LiveAt n (.primary j a) t x y where
  toAllowed := allowed_primary j a ha
  inner := by simp [code_primary]
  outer := by simp
  tube := by simp
  coupon := by simp
  halo hg := by rw [Label.G_primary] at hg; exact (Finsupp.single_apply_ne_zero.mp hg).1 ▸ hj

theorem beam_marked :
    (Label.beam l a).marked = Finsupp.single l.1 (if l.2 = R.r.mark then a else 0) := by
  apply Finsupp.ext
  intro τ
  rw [Label.marked_apply, Label.D_beam]
  obtain ⟨u, k⟩ := l
  classical
  simp only [Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : u = τ <;> simp [h]

theorem beam_code :
    R.pay.code (.beam l a) =
      Label.beam l a + (if l.2 = R.r.mark then a else 0) • R.pay.change l.1 := by
  rw [Payee.code, beam_marked, Payee.shift_single]

theorem beam_coupon :
    (R.pay.code (.beam l a)).E =
      (if l.2 = R.r.mark then a else 0) • R.pay.coupon l.1 := by
  rw [beam_code, Label.E_add, Label.E_beam, zero_add, Label.E_zsmul]
  rfl

theorem live_beam (hb : R.Braided N t x y) (cost : R.pay.cost (.beam l a) ≤ n)
    (ht : R.tube l n (x, y)) (hh : R.Heard l.1 t y)
    (hi : l.2 = R.r.mark → ∀ i, R.pay.coupon l.1 i ≠ 0 → (R.e i).Inner R.c (t, y)) :
    R.LiveAt n (.beam l a) t x y := by
  have inner {i} (he : (R.pay.code (.beam l a)).E i ≠ 0) : (R.e i).Inner R.c (t, y) := by
    rw [beam_coupon, Finsupp.smul_apply] at he
    split_ifs at he with hm
    · exact hi hm i (fun hc => he (by rw [hc, smul_zero]))
    · exact (he (zero_smul _ _)).elim
  exact {
    clear := Label.clear_beam ..
    cost := cost
    unique := fun hi hj => hb.solo (inner hi).outer (inner hj).outer
    inner := inner
    outer := by simp
    tube := fun hd => by
      rw [Label.D_beam] at hd
      exact (Finsupp.single_apply_ne_zero.mp hd).1 ▸ ht
    coupon := fun hd => by
      rw [Label.D_beam] at hd
      exact (Finsupp.single_apply_ne_zero.mp hd).1 ▸ hh _
    halo := by simp
  }

variable {e b k : ℕ}

theorem Pays.no_note (h : ℓ.E = 0) (letters : (R.pay.code ℓ).E.len ≤ e)
    (price : ∀ s, (R.load s ℓ).natAbs ≤ b) : R.Pays e b k ℓ x where
  mid := by simp [h]
  out _ := h
  letters := letters
  load _ := price _
  gap := by simp [h]

theorem pays_beam (letters : (R.pay.code (.beam l a)).E.len ≤ e) :
    R.Pays e b k (.beam l a) x :=
  .no_note rfl letters (by simp [load, loadS])

theorem pays_primary (ha : a.natAbs ≤ b) : R.Pays e b k (.primary j a) x :=
  .no_note rfl (by simp [code_primary]) (by simp [load, loadS, ha])

theorem load_note (s) :
    (R.load s (.note i a)).natAbs = a.natAbs * R.toll s i := by
  simp [load, loadS, Int.natAbs_mul]

theorem pays_note (letters : a.natAbs ≤ e)
    (price : ∀ s, R.InHalf s x → a.natAbs * R.toll s i ≤ b)
    (mid : R.InHalf .gate x → R.pay.internal i)
    (out : ¬ R.Quiet x)
    (gap : R.c.Gap R.center x → a.natAbs ≤ k) :
    R.Pays e b k (.note i a) x where
  mid hx _ he := by rw [Label.E_note] at he; exact (Finsupp.single_apply_ne_zero.mp he).1 ▸ mid hx
  out hx := (out hx).elim
  letters := by rw [code_note, Label.E_note, Word.len_single]; exact letters
  load hx := by rw [load_note]; exact price _ hx
  gap hx := by rw [Label.E_note, Word.len_single]; exact gap hx

end Road

/-! ## Reading the labels -/

namespace Road
variable (R : Road) (ℓ ℓ' : R.r.Label)
variable (a b : KV 3) (u : KV 4) (z : K × K)
variable (l : R.r.Leaf) (i : R.r.Carrier) (j : R.r.Glider) (n : ℤ)

@[simp] theorem freq_zero : R.freq 0 = 0 := Score.read_zero _

theorem freq_add : R.freq (ℓ + ℓ') = R.freq ℓ + R.freq ℓ' :=
  Score.read_add ..

@[simp] theorem freq_neg : R.freq (-ℓ) = -R.freq ℓ := Score.read_neg ..

@[simp] theorem freq_beam :
    R.freq (.beam l n) = n * (R.d l).freq :=
  (Score.read_beam _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem freq_note :
    R.freq (.note i n) = n * (R.e i).freq :=
  (Score.read_note _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem freq_primary :
    R.freq (.primary j n) = n * (R.g j).freq :=
  (Score.read_primary _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem tone_zero : R.tone 0 = 0 := Score.read_zero _

theorem tone_add : R.tone (ℓ + ℓ') = R.tone ℓ + R.tone ℓ' :=
  Score.read_add ..

@[simp] theorem tone_neg : R.tone (-ℓ) = -R.tone ℓ := Score.read_neg ..

@[simp] theorem tone_beam :
    R.tone (.beam l n) = n * (R.d l).tone :=
  (Score.read_beam _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem tone_note :
    R.tone (.note i n) = n * (R.e i).tone :=
  (Score.read_note _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem tone_primary :
    R.tone (.primary j n) = n * (R.g j).tone :=
  (Score.read_primary _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem tempo_zero : R.tempo 0 = 0 := Score.read_zero _

theorem tempo_add : R.tempo (ℓ + ℓ') = R.tempo ℓ + R.tempo ℓ' :=
  Score.read_add ..

@[simp] theorem tempo_neg : R.tempo (-ℓ) = -R.tempo ℓ := Score.read_neg ..

@[simp] theorem tempo_beam :
    R.tempo (.beam l n) = n * (R.d l).tempo R.c :=
  (Score.read_beam _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem tempo_note :
    R.tempo (.note i n) = n * (R.e i).tempo R.c :=
  (Score.read_note _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem tempo_primary :
    R.tempo (.primary j n) = n * (R.g j).tempo R.c :=
  (Score.read_primary _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem space_zero : R.space 0 z = 0 := Score.read_zero _

theorem space_add : R.space (ℓ + ℓ') z = R.space ℓ z + R.space ℓ' z :=
  Score.read_add ..

@[simp] theorem space_neg : R.space (-ℓ) z = -R.space ℓ z := Score.read_neg ..

@[simp] theorem space_beam :
    R.space (.beam l n) z = n * (R.d l).space z :=
  (Score.read_beam _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem space_note :
    R.space (.note i n) z = n * (R.e i).space z :=
  (Score.read_note _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem space_primary :
    R.space (.primary j n) z = n * (R.g j).space z :=
  (Score.read_primary _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem phase_zero : R.phase 0 a u = 0 := Score.read_zero _

theorem phase_add : R.phase (ℓ + ℓ') a u = R.phase ℓ a u + R.phase ℓ' a u :=
  Score.read_add ..

@[simp] theorem phase_neg : R.phase (-ℓ) a u = -R.phase ℓ a u := Score.read_neg ..

@[simp] theorem phase_beam :
    R.phase (.beam l n) a u = n * (R.d l).phase R.c a u :=
  (Score.read_beam _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem phase_note :
    R.phase (.note i n) a u = n * (R.e i).phase R.c a u :=
  (Score.read_note _ _ _).trans (zsmul_eq_mul _ _)

@[simp] theorem phase_primary :
    R.phase (.primary j n) a u = n * (R.g j).phase R.c a u :=
  (Score.read_primary _ _ _).trans (zsmul_eq_mul _ _)

end Road

omit [Request] [Design] [Forecast] in
@[elab_as_elim] theorem Register.Label.induct {r : Register} {motive : r.Label → Prop}
    (ℓ : r.Label) (zero : motive 0) (add : ∀ ℓ ℓ', motive ℓ → motive ℓ' → motive (ℓ + ℓ'))
    (beam : ∀ l n, motive (.beam l n)) (note : ∀ i n, motive (.note i n))
    (primary : ∀ j n, motive (.primary j n)) : motive ℓ := by
  obtain ⟨d, e, g⟩ := ℓ
  have hh : ((d, e, g) : r.Label) =
      ((d, 0, 0) : r.Label) + ((0, e, 0) : r.Label) + ((0, 0, g) : r.Label) := by
    change (d, e, g) = ((d + 0) + 0, (0 + e) + 0, (0 + 0) + g)
    simp
  rw [hh]
  refine add _ _ (add _ _ ?_ ?_) ?_
  all_goals clear hh
  · induction d using Finsupp.induction with
    | zero => exact zero
    | single_add a n d _ _ ih =>
      have h : motive (Finsupp.single a n + d, 0 + 0, 0 + 0) := add _ _ (beam a n) ih
      simpa using h
  · induction e using Finsupp.induction with
    | zero => exact zero
    | single_add a n e _ _ ih =>
      have h : motive (0 + 0, Finsupp.single a n + e, 0 + 0) := add _ _ (note a n) ih
      simpa using h
  · induction g using Finsupp.induction with
    | zero => exact zero
    | single_add a n g _ _ ih =>
      have h : motive (0 + 0, 0 + 0, Finsupp.single a n + g) := add _ _ (primary a n) ih
      simpa using h

namespace Road
variable (R : Road) (ℓ : R.r.Label)
variable (a b : KV 3) (u : KV 4)

theorem tempo_def :
    R.tempo ℓ = R.tone ℓ * R.c.b.pocketUnit * R.c.b.red := by
  induction ℓ using Register.Label.induct with
  | zero => simp
  | add _ _ h k => simp only [tempo_add, tone_add, h, k, add_mul]
  | _ => simp [Front.tempo, Chirp.tempo, mul_assoc]

theorem phase_def :
    R.phase ℓ a u = R.tone ℓ * (R.c.b.pocket u 0 + a 0) +
      R.freq ℓ * (R.c.b.pocket u 1 + a 1) + R.space ℓ (u 2, u 3) := by
  induction ℓ using Register.Label.induct with
  | zero => simp
  | add _ _ h k =>
    simp only [phase_add, tone_add, freq_add, space_add, h, k, add_mul]
    abel
  | _ => simp [Front.phase, Chirp.phase, mul_add, mul_assoc]

@[simp] theorem chirp_phase :
    (R.chirp ℓ).phase R.c a u = R.phase ℓ a u := (R.phase_def ℓ a u).symm

@[simp] theorem chirp_tempo :
    (R.chirp ℓ).tempo R.c = R.tempo ℓ := (R.tempo_def ℓ).symm

theorem phase_shift :
    R.phase ℓ (a + b) u = R.phase ℓ a u + (R.tone ℓ * b 0 + R.freq ℓ * b 1) := by
  simp only [phase_def, Pi.add_apply, mul_add]
  abel

end Road

/-! ## Frequency encoding -/

namespace Road

variable (R : Road)

/-- The key and frequencies checked to decode the spectrum through the
reserved wall: labels, not phases, separate sectors. -/
structure Keyed : Prop where
  key : R.key.Good R.c.wall
  balance : R.freqS.Balanced R.pay
  apart : R.freqS.Apart R.pay R.c.wall
  integer : ∀ ℓ, IntK (R.freq ℓ)

namespace Keyed

variable {R} (h : R.Keyed) (ℓ ℓ' : R.r.Label)
include h

theorem freq_see : R.freq (R.pay.see ℓ) = R.freq ℓ := h.balance.see ℓ

theorem hash_add : R.hash (ℓ + ℓ') = R.hash ℓ + R.hash ℓ' := h.key.hash_add R.pay ℓ ℓ'

theorem hash_neg : R.hash (-ℓ) = -R.hash ℓ := h.key.hash_neg R.pay ℓ

theorem pair_zero : R.pairFreq 0 = 0 := Prod.ext (freq_zero _) (h.key.hash_zero R.pay)

theorem pair_add : R.pairFreq (ℓ + ℓ') = R.pairFreq ℓ + R.pairFreq ℓ' :=
  Prod.ext (freq_add R ℓ ℓ') (h.hash_add ℓ ℓ')

theorem pair_neg : R.pairFreq (-ℓ) = -R.pairFreq ℓ := Prod.ext (freq_neg ..) (h.hash_neg ℓ)

theorem pair_see : R.pairFreq (R.pay.see ℓ) = R.pairFreq ℓ :=
  Prod.ext (h.freq_see ℓ) (R.key.hash_see _ _)

theorem pair_multiply :
    R.pairFreq (R.pay.see (ℓ + ℓ')) = R.pairFreq ℓ + R.pairFreq ℓ' := by
  rw [h.pair_see, h.pair_add]

theorem pair_int : CartInt (R.pairFreq ℓ) := by
  rintro (_ | _)
  · exact h.integer ℓ
  · exact h.key.hash_int R.pay ℓ

variable {ℓ ℓ'}

theorem inj (h₁ : R.pay.Allowed R.c.wall ℓ) (h₂ : R.pay.Allowed R.c.wall ℓ')
    (he : R.pairFreq ℓ = R.pairFreq ℓ') : ℓ = ℓ' :=
  h.key.identify h.apart h.balance h₁ h₂ (congrArg Prod.snd he) (congrArg Prod.fst he)

theorem active {n f} (hf : R.Sings n f) (hn : n ≤ R.c.wall)
    {u θ a} (hl : R.pay.Allowed R.c.wall ℓ) (hu : u ∈ R.c.box)
    (hp : R.proj f ℓ (R.point θ a u) ≠ 0) : R.Active n ℓ a u := by
  obtain ⟨_, ha, he⟩ := hf.spectrum hu (h.pair_int ℓ) hp
  exact h.inj (ha.toAllowed.mono hn) hl he ▸ ha

end Keyed

end Road

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
