module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Coil

/-!
# Angular grids for the annular actuators

Specifications for lattices of chord centers. In pocket geometry,
the centers in each aperture fill an interval at regular spacing;
in ring geometry they go around. We speak also of center **hulls**
(in the ring there is no gap to a hull; in pocket geometry take
the hulls separately for the different apertures and their turns).

Each ribbon is sparse; a whole palette can have very fine spacing.
We record

* gap geometry,
* how an entire grid is displayed in ribbons,
* reading sparse centers when rendering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide

/-! ## Scanning a ribbon -/

namespace Ribbon

/-- Real search. The returned integers if any are: sector index
and added turn count (zero in nonperiodic search). -/
def scan (r : Ribbon ℝ) (periodic : Bool) (period dist y : ℝ) : Option (ℤ × ℤ) :=
  open Classical in
  if h : ∃ w : ℤ × ℤ,
    0 ≤ (w.1 : ℝ) ∧ (w.1 : ℝ) + 1 / 2 ≤ r.count ∧ (periodic = false → w.2 = 0) ∧
    |y - (r.first + w.1 * r.step + w.2 * period)| ≤ dist
  then some h.choose
  else none

variable [Zoom]

/-- Allowable indices. -/
structure Touch (r : Ribbon K) (periodic : Bool) (i n : K) : Prop where
  index : IntK i
  turn : IntK n
  nonneg : 0 ≤ i
  lt : i < r.count
  zero : periodic = false → n = 0

def loc (r : Ribbon K) (period i n : K) : K :=
  r.first + i * r.step + n * period

end Ribbon

def circuit [Zoom] (b : Ann K) : K := b.a * (2 * K.pi)

class Scanner : Prop where
  scan [Zoom] {r : Ribbon K} {d : Hy (Ribbon ℝ)} (hr : r.Renders d)
      (hc : IntK r.count) (periodic : Bool)
      {p : K} {u : Hy ℝ} (hp : Reads p u) (hpos : 0 < p)
      {dist : K} {v : Hy ℝ} (hv : Reads dist v)
      {y : K} {z : Hy ℝ} (hy : Reads y z) :
    (∃ i n, ∃ ii nn : Hy ℤ, Reads i (↑ii) ∧ Reads n (↑nn) ∧
      r.Touch periodic i n ∧ |y - r.loc p i n| ≤ dist ∧
      Ev (d.scan periodic u v z = some (ii, nn))) ∨
    (Ev (d.scan periodic u v z = none) ∧
      ∀ i n, r.Touch periodic i n → dist ≤ |y - r.loc p i n|)
  sep [Zoom] {p : Pattern} {r : Ribbon K}
      (hp : p.Valid) (hr : r.Good p)
      {i j m n : K} (hi : r.Touch true i m) (hj : r.Touch true j n)
      (hy : |r.loc (circuit p.b) i m - r.loc (circuit p.b) j n| < r.step) :
    i = j ∧ m = n
  separate [Zoom] {p : Pattern} {r : Ribbon K}
      (hp : p.Valid) (hr : r.Good p)
      {y y' t : K} (hy : r.Center y) (hy' : r.Center y') (ht : Turn t)
      (h : |y + p.b.a * t - y'| < r.step) : y = y' ∧ t = 0

variable [Zoom]

/-! ## Aperture gap -/

/-- Door centers in pocket angle units including all turns. -/
def Post (b : Ann K) (y : K) : Prop :=
  ∃ i v, Turn v ∧ y = b.a * (b.center i + v)

def apGap (b : Ann K) (y : K) : K :=
  Classical.epsilon fun r => (∃ z, Post b z ∧ r = |y - z|) ∧ ∀ z, Post b z → r ≤ |y - z|

structure Posts (b : Ann K) : Prop where
  sep {y z} : Post b y → Post b z → |y - z| ≤ 10 * (b.a * b.door) → y = z
  nearest (y) : ∃ z, Post b z ∧ apGap b y = |y - z|
  le (y) {z} : Post b z → apGap b y ≤ |y - z|
  near {y z} : Post b z → |y - z| ≤ 4 * (b.a * b.door) → apGap b y = |y - z|
  lip (y z) : |apGap b y - apGap b z| ≤ |y - z|
  turn (y) {t} : Turn t → apGap b (y + b.a * t) = apGap b y
  rev (y) : apGap b (-y) = apGap b y
  ap (d : Dial K) (k y) :
    d.Ap b k y ↔
      b.orient = 1 ∨ ∀ r : ℝ, 0 < r → apGap b y ≤ d.edge b k + K.real r * d.Δ
  lifts : Lifts (apGap b)

class PostTheory : Prop where
  posts [Zoom] {a : Ann K} {w : ℝ} : a.Regular w → Posts a
  reader : ∃ f : Ann ℝ → ℝ → ℝ, ∀ [Zoom] {a : Ann K} {w : ℝ} {u : Hy (Ann ℝ)},
    a.Regular w → a.Link u → Models (apGap a) (f u)

/-! ## Comb and center gaps -/

structure Comb where
  /-- Spacing. -/
  v : K
  /-- Radius of each aperture interval. -/
  radius : K
  /-- Distance to the nearest center. -/
  gap : K → K

namespace Comb
variable (g : Comb)

def Tooth (y : K) : Prop := g.gap y = 0

/-- Distance to the hulls. -/
def hull (b : Ann K) (y : K) : K :=
  if b.orient = 1 then 0 else max 0 (apGap b y - g.radius)

def West (b : Ann K) (y : K) : Prop :=
  b.orient = -1 ∧ ∃ z, Post b z ∧ y = z - g.radius

def East (b : Ann K) (y : K) : Prop :=
  b.orient = -1 ∧ ∃ z, Post b z ∧ y = z + g.radius

open Classical in
def side (b : Ann K) (y : K) : K :=
  if g.West b y then -1 else if g.East b y then 1 else 0

/-- Geometry of gaps and endpoints at aperture rung k.
We set a would-be radius even in ring geometry. -/
structure Good (p : Pattern) (k : K) : Prop where
  posts : Posts p.b
  pos : 0 < g.v
  small : g.v ≤ p.ℓ
  radius : High p.room (g.radius - p.d.edge p.b k)
  bound : g.radius ∈ Set.Icc (0.49 * (p.b.a * p.b.door)) (0.51 * (p.b.a * p.b.door))

  sep {y z} : g.Tooth y → g.Tooth z → |y - z| < g.v → y = z
  nearest (y) : ∃ z, g.Tooth z ∧ g.gap y = |y - z|
  lip (y z) : |g.gap y - g.gap z| ≤ |y - z|
  turn (y) {t} : Turn t → g.gap (y + p.b.a * t) = g.gap y
  rev (y) : g.gap (-y) = g.gap y

  inside {y} : g.hull p.b y = 0 → g.gap y ≤ g.v / 2
  outside {y} : g.hull p.b y ≠ 0 → g.gap y = g.hull p.b y
  west {y} : g.West p.b y → g.Tooth y
  east {y} : g.East p.b y → g.Tooth y
  left {y} : g.Tooth y → ¬ g.West p.b y → g.Tooth (y - g.v)
  right {y} : g.Tooth y → ¬ g.East p.b y → g.Tooth (y + g.v)

  ap {y} : g.Tooth y → p.d.Ap p.b k y
  inner {y} : p.d.Ap p.b (k+1) y → g.hull p.b y = 0
  lifts : Lifts g.gap

namespace Good
variable {g} {p : Pattern} {k : K} (h : g.Good p k)
include h

theorem nonneg (y) : 0 ≤ g.gap y := by
  obtain ⟨_, _, e⟩ := h.nearest y
  exact e.symm ▸ abs_nonneg _

theorem le (y) {z} (hz : g.Tooth z) : g.gap y ≤ |y - z| := by
  have := (abs_le.mp (h.lip y z)).2
  rwa [show g.gap z = 0 from hz, sub_zero] at this

theorem hull_zero {y} (hy : g.Tooth y) : g.hull p.b y = 0 := by
  by_contra hn
  exact hn ((h.outside hn).symm.trans hy)

end Good
end Comb

/-! ## Layout by ribbons -/

def mirror (rev : Bool) (y : K) : K := if rev then -y else y

/-- A ribbon displays this actual center. -/
def Ribbon.Shows (r : Ribbon K) (b : Ann K) (rev : Bool) (y : K) : Prop :=
  ∃ z t, r.Center z ∧ Turn t ∧ y = mirror rev z + b.a * t

abbrev Coil.Shows (c : Coil) (y : K) : Prop :=
  c.ribbon.Shows c.b c.rev y

/-- A family of ribbons displaying the whole comb without repetitions. -/
structure Comb.Displays {ι : Type} (g : Comb) (p : Pattern)
    (used : ι → Prop) (rev : ι → Bool) (r : ι → Ribbon K) : Prop where
  ribbon {i} : used i → (r i).Good p
  tooth {i y} : used i → (r i).Shows p.b (rev i) y → g.Tooth y
  full {y} : g.Tooth y → ∃ i, used i ∧ (r i).Shows p.b (rev i) y
  unique {i j y} : used i → used j →
    (r i).Shows p.b (rev i) y → (r j).Shows p.b (rev j) y → i = j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
