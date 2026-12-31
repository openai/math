module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.RunnerThreshold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Tin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadPayload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadLoaderTicket

/-!
# Loader operations

API for the junction with loads, ADS jbelt, dann, dstations.

This API lets the station solvers work without having to see how to
make the width conversions. For instance, after improving low-tier
edits we can recover a high-tier expansion of a residual which
actually has its earned valuation (up to a small loss), even though
the proof of its allowed form could involve significant cancellations.

We use:
* the same eligibilities (`Ticket` and `LoaderTicket`) everywhere;
* a tier of widths and ink budget;
* a book and speed (including any needed corrections to the modulations).

First group of results: the low solve. Work one ink at a time.
* `Grain`: tape rules at a junction, so that the `Plank` invariant
  can be re-established on WKB outputs.
* `Encoder`: from lit profiles at one ink for each side, make a new
  metric term. Has support and stays on tape. Metrics are not
  densities here.
* `DecoderD`, `DecoderB`: from matrix or vector densities (a pair,
  base and actual), form the terms on the two sides. The result is
  again lit in the appropriate band, with **no loss**: thus the
  process can be iterated. (One can also relax widths along the way.)
* `Seedling`: beyond rules for edits one needs to include the base
  terms, in particular supplying profiles to account for
  throughs. The tape test on this insertion is in `Harvest`.

Second group, in `Cellar`: high precision. Here one works
simultaneously over many inks, and including new changes in the
wind. Decode arbitrary density changes on tape into sparse marker
tables. Changes to the surrogate residual are among these changes.
`Yard` handles terms on a particular aperture in the angle, for
handling solvability conditions. The encoding operation (`wrap`)
now also needs a version for matrix densities.

Finally, a wind with this certificate through a suitable budget has
the vouchers needed for future calculations and for the optical
weld.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D
open scoped ComplexConjugate

section

variable [Request] [Design] [Forecast] [Zoom]

namespace Chamber

/-! ## Requisites -/

variable (c : Chamber) (s : Stage) {b : Book} (v : Speed b)

variable (r l : ℝ)

/-- Single-ink armor rules at the indicated widths, up to the arm cap. -/
structure Grain : Prop where
  cap_full : c.full.cap ≤ s.armCap
  cap_silent : c.silent.cap ≤ s.armCap
  stable (k : ℕ) (m) : Hull.Stable (c.Plank s v k r l m)
  one : c.Plank s v 0 r l 0 1
  mul {k k' m n f g} : k + k' ≤ s.armCap →
    c.Plank s v k r l m f → c.Plank s v k' r l n g →
    c.Plank s v (k + k') r l (m + n) (f * g)
  cue {f} : f ∈ c.full.air.cue →
    c.Plank s v 0 r l 0 (Track.signal (still ∘ Prod.snd) f)
  move {k m f E} : k ≤ s.armCap → E ∈ c.full.air.move →
    c.Plank s v k r l m f →
    c.Plank s v k r l m (Track.echo (still ∘ Prod.snd) E f)
  translate : ∃ w, ∀ {k m f}, k ≤ s.armCap → c.Plank s v k r l m f →
    ∀ h, Price w h → c.Plank s v k r l m (Strip.shift h f)
  /-- Axial test in the Ward calculation. -/
  spin {k m f} : k ≤ s.armCap → c.Plank s v k r l m f →
    ∀ u ∈ c.Cradle s (0.70 * s.front), ∀ t a z,
      f t (a + ![0,z,0], c.pen s u) =
      KC.phase ((b.charge m.word).2 * z) * f t (a, c.pen s u)
  active {k m f} : k ≤ s.armCap → c.Plank s v k r l m f →
    ∀ u ∈ c.Cradle s (0.70 * s.front), ∀ t a, f t (a, c.pen s u) ≠ 0 →
      b.Sector s m ∧ s.Energy (s.frame.lab (b.charge m.word)) (s.overlapCoord u)

/-- An edited metric term, suitable for introduction even with relatively
low precision. -/
structure Cut (g : MF) : Prop where
  wide : UniformZ c.gauge (fun z : Sky × K4 => z.1.turn.pull g z.2)
  periodic (a : Sky) : Period s a → a.turn.pull g = g
  tail {X} : c.ann.level X ≤ -2 * s.front → g X = 0

/-- At the indicated widths. -/
structure Inserted (k : ℕ) (m : Ink b.Wave) (g : MF) : Prop extends c.Cut s g where
  bundle : c.Bundled s v m k r l (fun t => if t then g else 0)

/-- Conditions on a term to encode. -/
def Seeds (k : ℕ) (m : Ink b.Wave) (h : ℤˣ → Beat → MF) : Prop :=
  (∀ e, b.Spray s r l m (h e)) ∧ (h ≠ 0 → m.card ≤ k)

/-- Modulation closeness for payload changes. -/
def PhaseNear (v' : Speed b) (m : Ink b.Wave) (p : ℝ) : Prop :=
  ∀ t, Price p (KC.phase (v.phase s m.word t) - KC.phase (v'.phase s m.word t))

/-! ## Encoding -/

structure Encoder : Prop where
  encode {k m h} : k ≤ s.armCap → Seeds s r l k m h →
    c.Inserted s v r l k m (c.encode s v m h)
  pull {k m h} : k ≤ s.armCap → Seeds s r l k m h →
    ∀ u ∈ s.U,
      c.pullG s (c.encode s v m h) u =
        s.χtail (c.ann.level (c.pen s u)) •
          ((1 - s.hush u) • v.pour s m (h (-1)) u + s.hush u • v.pour s m (h 1) u)
  price {p k m h} : Seeds s r l k m h → Price p h →
    Price (p - s.fy 10) (c.encode s v m h)
  lip {p q k m h} {v' : Speed b} :
    Seeds s r l k m h → Price p h → PhaseNear s v v' m q →
    Price (p + q - s.fy 10) (c.encode s v m h - c.encode s v' m h)
  bar {k m h} : k ≤ s.armCap → Seeds s r l k m h →
    bar (c.encode s v m h) = c.encode s v m.flip (fun e i => bar (h e (-i)))
  sym {k m h} : Seeds s r l k m h → (∀ e i, SymF (h e i)) →
    SymF (c.encode s v m h)
  lifts {h : Ink b.Wave → ℤˣ → Beat → MF} :
    (∀ m, Seeds s r l s.armCap m (h m)) →
    (∀ e, Lifts (fun z : Ink b.Wave × Beat × K4 => h z.1 e z.2.1 z.2.2)) →
    Lifts (fun z : Ink b.Wave × K4 => c.encode s v z.1 (h z.1) z.2)

structure DecoderD : Prop where
  decode {k m g} : k ≤ s.armCap → c.Bundled s v m k r l g →
    ∀ e, b.Spray s r l m (c.decodeD s v m g e)
  pull {k m g} : k ≤ s.armCap → c.Bundled s v m k r l g →
    ∀ u ∈ c.Cradle s (0.70 * s.front), ∀ e, s.half e u →
      v.pour s m (c.decodeD s v m g e) u =
        c.toPenD s u ((if e = -1 then g true - g false else g true) (c.pen s u))
  quiet {k m g} : k ≤ s.armCap → c.Bundled s v m k r l g →
    ∀ i, s.Misted (0.98 * s.w) (c.decodeD s v m g 1 i)
  price {p m} {g : Bool → MF} : (∀ t, Lifts (g t)) → Price p g →
    Price (p - s.fy 10) (c.decodeD s v m g)
  lip {p q k m g} {v' : Speed b} :
    c.Bundled s v m k r l g → Price p g → v'.Valid s l → PhaseNear s v v' m q →
    Price (p + q - s.fy 10) (c.decodeD s v m g - c.decodeD s v' m g)
  bar {k m g} : c.Bundled s v m k r l g →
    ∀ e i, bar (c.decodeD s v m g e i) =
      c.decodeD s v m.flip (fun t => bar (g t)) e (-i)
  sym {k m g} : c.Bundled s v m k r l g → (∀ t, SymF (g t)) →
    ∀ e i, SymF (c.decodeD s v m g e i)
  lifts {g : Ink b.Wave → Bool → MF} :
    (∀ m, c.Bundled s v m s.armCap r l (g m)) →
    (∀ t, Lifts (fun z : Ink b.Wave × K4 => g z.1 t z.2)) →
    ∀ e, Lifts (fun z : Ink b.Wave × Beat × K4 => c.decodeD s v z.1 (g z.1) e z.2.1 z.2.2)

def vbar (f : VF) : VF := fun X i => conj (f X i)

structure DecoderB : Prop where
  decode {k m g} : k ≤ s.armCap → c.Tied s v m k r l g →
    ∀ e, b.Spray s r l m (c.decodeB s v m g e)
  pull {k m g} : k ≤ s.armCap → c.Tied s v m k r l g →
    ∀ u ∈ c.Cradle s (0.70 * s.front), ∀ e, s.half e u →
      v.pour s m (c.decodeB s v m g e) u =
        c.toPenB s u ((if e = -1 then g true - g false else g true) (c.pen s u))
  quiet {k m g} : k ≤ s.armCap → c.Tied s v m k r l g →
    ∀ i, s.Misted (0.98 * s.w) (c.decodeB s v m g 1 i)
  price {p m} {g : Bool → VF} : (∀ t, Lifts (g t)) → Price p g →
    Price (p - s.fy 10) (c.decodeB s v m g)
  lip {p q k m g} {v' : Speed b} :
    c.Tied s v m k r l g → Price p g → v'.Valid s l → PhaseNear s v v' m q →
    Price (p + q - s.fy 10) (c.decodeB s v m g - c.decodeB s v' m g)
  bar {k m g} : c.Tied s v m k r l g →
    ∀ e i, vbar (c.decodeB s v m g e i) =
      c.decodeB s v m.flip (fun t => vbar (g t)) e (-i)
  lifts {g : Ink b.Wave → Bool → VF} :
    (∀ m, c.Tied s v m s.armCap r l (g m)) →
    (∀ t, Lifts (fun z : Ink b.Wave × K4 => g z.1 t z.2)) →
    ∀ e, Lifts (fun z : Ink b.Wave × Beat × K4 => c.decodeB s v z.1 (g z.1) e z.2.1 z.2.2)

/-! ## Through terms -/

/-- Beat data on each side agreeing with the throughs. -/
structure Through (c : Chamber) (s : Stage) (G : Rest) (j : Metric)
    (b : Book) (h : ℤˣ → Beat → MF) : Prop where
  spray (e) : b.Spray s (0.323 * s.w) s.firstBand 0 (h e)
  sym (e i) : SymF (h e i)
  bar (e i) : bar (h e i) = h e (-i)
  price : Price (s.fy s.entry) h
  left {u} : u ∈ c.Cradle s (0.70 * s.front) → s.half (-1) u →
    s.wash (G.g + j) u + (∫ᶻ i, h (-1) i u ∂s.beats) =
      c.pullG s (c.lead.g 0) u
  right {u} : u ∈ c.Cradle s (0.70 * s.front) → s.half 1 u →
    s.wash G.g u + (∫ᶻ i, h 1 i u ∂s.beats) = s.wash c.shh u

/-- Beat expansion of a quiet-periodic coefficient. -/
structure Lantern (s : Stage) (b : Book) (F : K4 → KC) (h : Beat → K4 → KC) : Prop where
  lifts : Lifts (Function.uncurry h)
  allowed (i) : h i ≠ 0 → s.Allows s.firstBand i ∧ i.2 = 0
  cane (i) : b.Cane s 0 (s.sound i) (h i)
  uniform (i) : UniformZ s.bandN (h i)
  price {p} : Price p F → Price p h
  exact (u) : F (dil s.α u) = ∫ᶻ i, h i u ∂s.beats

/-- Terms available even before choosing a book or speed. -/
structure Seedling (G : Rest) (j : Metric) : Prop where
  through : ∃ h, ∀ b, b.Valid s → c.Through s G j b h
  lantern (F : K4 → KC) :
    UniformZ (s.fy (0.7 * s.b')) F →
    (∀ y a b k, IntK k → IntK (s.fast * (s.ct * a / (2 * K.pi) + s.τ * k)) →
      F (y + shift4 a b k) = F y) →
    ∃ h, ∀ b, b.Valid s → Lantern s b F h
  active {u} : u ∈ s.U → s.half (-1) u → 0.9 * c.xJ ≤ c.ann.level (c.pen s u)
  quiet {u} : u ∈ s.U → s.half 1 u → 0 ≤ c.ann.level (c.pen s u) →
    Price (s.fy (0.98 * s.w)) (s.α * u 2)
  tiptoe {u} : u ∈ s.U →
    c.pullG s (c.tiptoe s) u =
      s.χtail (c.ann.level (c.pen s u)) • s.hush u •
        (s.wash c.shh u - c.pullG s (c.lead.g 0) u)
  wide : c.Cut s (c.tiptoe s)
  price : Price (c.z.x * c.z.menu.v 225) (c.tiptoe s)
  extra_price (t : Bool) :
    Price (c.z.x * c.z.menu.v 225) (c.extra s t)
  uniform (t : Bool) :
    UniformZ c.silent.room (fun z : Sky × K4 => z.1.turn.pull (c.extra s t) z.2)
  sym_tip : SymF (c.tiptoe s)
  bar_tip : bar (c.tiptoe s) = c.tiptoe s
  sym (t : Bool) : SymF (c.extra s t)
  bar (t : Bool) : bar (c.extra s t) = c.extra s t

/-- Common loader rules; absolute tone width, raw sleeve width. -/
structure Harvest : Prop extends c.Grain s v r l, c.Encoder s v r l where
  decoderD : c.DecoderD s v r l
  decoderB : c.DecoderB s v r l
  rear_level {X} : X ∈ c.forest s r → -2 * s.front ≤ c.ann.level X →
    Price (s.fy r) (c.ann.level X)
  extra : c.Bundled s v 0 1 r l (c.extra s)

/-! ## High rescue -/

variable (k : ℕ)

/-- Contribution to the residual from a ledge where retaining some
incoming error is allowed. We taper it also at the tail. -/
def stub : MF := fun X =>
  (s.χtail (c.ann.level X) * (1 - c.shadow (c.ann.level X))) • (c.lead.take 0).F1 X

structure Boxed (r : ℝ) (k : ℕ) (g : MF) : Prop extends c.Cut s g where
  sym : SymF g
  real : bar g = g
  cargo : c.Cargo s v k r s.lastBand g

/-- Results of marshalling at the high stations (trellis input). -/
structure Wrapped (r : ℝ) (k : ℕ) (h : Ink b.Wave → Beat → MF) : Prop where
  metric : c.Boxed s v r k (c.marshalG s (v.sumAll s k h))
  density : c.Boxed s v r k (c.marshalD s (v.sumAll s k h))
  pullG {u} : u ∈ s.U →
    c.pullG s (c.marshalG s (v.sumAll s k h)) u =
      s.χtail (c.depth s u) • v.sumAll s k h u
  pullD {u} : u ∈ s.U →
    c.carry s (c.marshalD s (v.sumAll s k h)) u =
      s.χtail (c.depth s u) • v.sumAll s k h u
  priceG {p} : Price p h → Price (p - s.fy 40) (c.marshalG s (v.sumAll s k h))
  priceD {p} : Price p h → Price (p - s.fy 40) (c.marshalD s (v.sumAll s k h))

/-- If we put a hard edit on its own tape, it retains even an angular
support restriction. -/
structure Yard (σ : K) : Prop where
  sound : c.full.air.Sound (still ∘ Prod.snd) Set.univ (c.sashTape s v k s.lastBand σ)
  star {f} : c.Sash s v k s.lastBand σ f → c.Sash s v k s.lastBand σ (fun z => conj (f z))
  wide {f} : c.Sash s v k s.lastBand σ f → UniformZ c.gauge f
  copper {f} : c.Sash s v k s.lastBand σ f → c.Copper s v k r s.lastBand f
  support {f} : c.Sash s v k s.lastBand σ f → ∀ a X, f (a,X) ≠ 0 →
    X ∈ c.tussock s σ ∧ 0.99 * c.xJ ≤ c.ann.level X
  pack {h} : v.Trellis s k r h →
    (∀ m i u, h m i u ≠ 0 → (b.charge m.word).2 ≠ 0 ∧ Tassel s σ (u 3)) →
    ∀ i j, c.Sash s v k s.lastBand σ
      (fun z => z.1.turn.pull (c.marshalD s (v.sumAll s k h)) z.2 i j)

/-- Loader operations at a high tier (last beat width). -/
structure Cellar : Prop where
  stub : (c.lead.scene still).Fine → c.Cargo s v c.full.cap r s.lastBand (c.stub s)
  diff {w : Wind c.full} :
    (c.lead.scene still).Fine → (w.scene still).Fine →
    c.Fort s v k r s.lastBand w →
    1 ≤ k → k * c.full.cap ≤ s.armCap →
    c.Cargo s v (k * c.full.cap) r s.lastBand ((w.take 0).F1 - (c.lead.take 0).F1)

  wrap {h} : v.Trellis s k r h → c.Wrapped s v r k h
  openBox {g p} :
    c.Cargo s v k r s.lastBand g →
    (∀ X ∈ c.Trail s (0.74 * s.front), (g X).IsSymm) →
    Set.EqOn (bar g) g (c.Trail s (0.74 * s.front)) →
    Raw.PriceOn (c.Trail s (0.74 * s.front)) p g →
    ∃ h, v.Trellis s k r h ∧ Price (p - s.fy 10) h ∧
      Set.EqOn (v.sumAll s k h) (c.carry s g) (c.Cradle s (0.9 * s.front))
  yard {σ} : c.AllowsTassel s σ → c.Yard s v r k σ
  fitting {w} :
    k ≤ s.m.v 241.33 → c.Fort s v k r s.lastBand w →
    ∀ j : Ray.Junction, j.toStage = s → j.book = b →
      Eye.Fitting j c.toRoom s.mesh w
  exit {w} :
    k ≤ s.m.v 241.33 → c.Fort s v k r s.lastBand w →
    ∃ lg, (Pass.leave s.toParams c.dial.a s.front).Voucher c.ann c.dial.a still w lg

end Chamber
end

open Chamber in
/-- Operations for junction problems with load. -/
class LoaderTheory [Request] [Design] [Forecast] : Prop where
  seedling [Zoom] {c : Chamber} {s : Stage} {G w j} :
    c.Ticket s G w j → c.LoaderTicket s → c.Seedling s G j
  harvest [Zoom] {c : Chamber} {s : Stage} {G w j}
      {b : Book} {v : Speed b} {r l} :
    c.Ticket s G w j → c.LoaderTicket s → b.Valid s → v.Valid s l →
    s.Tier 0 r l → c.Harvest s v r l
  cellar [Zoom] {c : Chamber} {s : Stage} {G w j}
      {b : Book} {v : Speed b} {r k} :
    c.Ticket s G w j → c.LoaderTicket s → b.Valid s → v.Valid s s.lastBand →
    s.Tier k r s.lastBand → c.Cellar s v r k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
