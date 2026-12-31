module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw

/-!
# Windows for ruling charts

In making staves there are several fields to push onto spacetime.
Besides the aperture signals themselves we want inverse charts;
for a tiled pen we want phases, frequencies and the larger sail.
We can do these jobs together when the fields are coherent through
overlapping charts. This file provides a criterion using forward
geometry only (including for renderability). It's quantitative,
including analyticity in the presence of spectators.

See also `B.Stave.Law` for the vocabulary of staves, including the
DSL ruling charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Stave Ultra ZoomCalc
open scoped Matrix

/-! ## Window and paint

A single position map on the ruling cylinder, and tags selecting
several sheets. For example, with a longitude deck ambiguity,
we can use two short intervals covering one turn together.
We may put a lot of light on the cylinder, including on all turns.
At a position receiving any light, we want all nonzero contributions
to agree, and this contribution also coming through *all* sheets
showing that position. This applies more generally to paint
(see `Coats`).
-/

/-- One window. The last two fields are scratch for rendering. -/
structure Window (A : Type) where
  pos : Coord A → Fin 4 → A
  tag : Branch → Coord A → A
  origin : Fin 4 → A
  tau : A

/-- Paint field on a cylinder. -/
abbrev Paint (A : Type) := Coord A → A

variable [Zoom] {ρ : Type}
local notation "V" => (ρ → K)

namespace Window

structure Renders (w : Window K) (q : Hy (Window ℝ)) : Prop where
  pos : Models w.pos q.pos
  tag (j) : Models (w.tag j) (q.tag j)
  origin : Reads w.origin q.origin
  tau : Reads w.tau q.tau

/-- On some sheet. -/
def Tagged (w : Window K) (a : Coord K) : Prop :=
  ∃ j, 1 / 10 < w.tag j a

/-- Position Jacobian (columns for launch coordinates, then ruling). -/
def jac (w : Window K) (a : Coord K) : Wing.M4 :=
  Matrix.of fun i j => difZ w.pos a (Wing.unit j) i

/-- Position map conditioning at a given point. -/
structure Clear (h : ℝ) (w : V → Window K) (v : V) (a : Coord K) : Prop where
  rate {u} : Price 0 u →
    Price (-h) (difZ (fun z : V × Coord K => (w z.1).pos z.2) (v, a) u)
  jac : Low h ((w v).jac a).det

/-- Window criterion on families. `h` is their fee. -/
structure Quality (h : ℝ) (w : V → Window K) : Prop where
  nonneg : 0 ≤ h
  pos : UniformZ h (fun z : V × Coord K => (w z.1).pos z.2)
  tag (j) : UniformZ h (fun z : V × Coord K => (w z.1).tag j z.2)
  origin : Lifts (fun v => (w v).origin)
  tau : Lifts (fun v => (w v).tau)
  tau_pos (v) : 0 < (w v).tau
  tau_high (v) : High (10^4 * h) (w v).tau

  dye (v j a) : (w v).tag j a ∈ Set.Icc 0 1
  unique (v j) {a b} : 1 / 10 < (w v).tag j a → 1 / 10 < (w v).tag j b →
    (w v).pos a = (w v).pos b → a = b
  clear {v a} : (w v).Tagged a → Clear h w v a
  growth {v a} : (w v).Tagged a →
    Cart.size a ≤ (1 + Cart.size ((w v).pos a - (w v).origin) + (w v).tau⁻¹)^2

end Window

/-- Paint criterion. We can coat a window many times. -/
structure Coats (w : Window K) (L : Paint K) : Prop where
  bound (a) : L a ∈ Set.Icc 0 1
  cover {a} : 0 < L a → ∃ b j, w.pos a = w.pos b ∧ 9/10 ≤ w.tag j b
  agree {a b} : w.pos a = w.pos b → 0 < L a → (0 < L b ∨ w.Tagged b) → L a = L b

/-- Deck conditions at a duplicate lift, as needed to build a chart with
`L` as its light. -/
structure Deck (w : Window K) (L : Paint K) (a b : Coord K) : Prop where
  snd : a.2 = b.2
  light (s) : L (a.1, s) = L (b.1, s)
  pos {s} : 0 < L (a.1, s) → w.pos (a.1, s) = w.pos (b.1, s)
  dif : difZ w.pos a = difZ w.pos b

structure CoatChart (w : Window K) (L : Paint K) : Prop extends Coats w L where
  deck {a b} : 0 < L a → 0 < L b → w.pos a = w.pos b → Deck w L a b

/-- Width condition. To push paint at width `p`, allow this margin
both for construction of the chart and for its distortion. -/
structure CoatWidth (h p : ℝ) (L : V → Paint K) : Prop where
  margin : 10^4 * h ≤ p
  light : UniformZ (p - 100 * h) (Function.uncurry L)

/-- Chart criterion on paint through quality windows. It includes
position conditioning through all positive light, here budgeted at
`η/8` (for chart budget `η`). -/
structure CoatQuality (h p η : ℝ) (w : V → Window K) (L : V → Paint K)
    : Prop extends CoatWidth h p L where
  law (v) : CoatChart (w v) (L v)
  nonneg : 0 ≤ η
  clear {v a} : 0 < L v a → Window.Clear (η / 8) w v a

/-! ## Tile windows -/

/-- Pair of windows to rig a tile; use `phase = sign * theta` with
a `Wing`. -/
structure Warm (A : Type) where
  window : Bool → Window A
  phase : Bool → Launch A → A

namespace Warm

structure Renders (c : Warm K) (d : Hy (Warm ℝ)) : Prop where
  window (i) : (c.window i).Renders (d.window i)
  phase (i) : Models (c.phase i) (d.phase i)

/-- Coherence criterion: across lifts with positive flag or tagged,
where at least one has positive flag, phases agree modulo integers. -/
structure Aligned (c : Warm K) (f : Bool → Paint K) : Prop where
  flag (i) : Coats (c.window i) (f i)
  agree {i j a b} : (c.window i).pos a = (c.window j).pos b →
    0 < f i a → (0 < f j b ∨ (c.window j).Tagged b) →
    IntK (c.phase i a.1 - c.phase j b.1)

/-- Criterion for a tile with fixed flags, at given gear. -/
structure Quality (h : ℝ) (r : Gear) (c : V → Warm K) (f : V → Bool → Paint K) : Prop where
  valid : r.Valid
  tiled : r.tiled = true
  window (i) : Window.Quality h (fun v => (c v).window i)
  phase (i) : UniformZ h (fun z : V × Launch K => (c z.1).phase i z.2)
  rate {v i a} : ((c v).window i).Tagged a → ∀ {u}, Price 0 u →
    Price (-r.pitch - h) (difZ (fun z : V × Launch K => (c z.1).phase i z.2) (v, a.1) u)
  aligned (v) : (c v).Aligned (f v)
  flag (i) : CoatWidth h r.b (fun v => f v i)

end Warm

/-! ## Mechanism for pushing forward -/

/-- Functions, all on a single snapshot. -/
structure Mechanism (A : Type) where
  back : Window A → Branch → (Fin 4 → A) → Coord A
  share : Window A → Branch → (Fin 4 → A) → A
  freq : Warm A → (Fin 4 → A) → Fin 4 → A

namespace Mechanism

variable {A : Type} [Field A]

/-- Paint pushed to spacetime. -/
def push (m : Mechanism A) (w : Window A) (L : Paint A) (x : Fin 4 → A) : A :=
  ∑ j, m.share w j x * L (m.back w j x)

/-- Chart with the given light. Only light and pad depend on the paint. -/
def chart (m : Mechanism A) (w : Window A) (L : Paint A) : Chart A where
  pos := w.pos
  back := m.back w
  share := m.share w
  light := L
  pad := m.push w L

/-- Union of signals through warm windows. -/
def both (m : Mechanism A) (c : Warm A) (L : Bool → Paint A) (x : Fin 4 → A) : A :=
  let a := fun i => m.push (c.window i) (L i) x
  1 - (1 - a false) * (1 - a true)

/-- Sail with flags `f`. Frequency depends only on the warm windows. -/
def sail (m : Mechanism A) (c : Warm A) (f : Bool → Paint A) : Sail A where
  flag := m.both c f
  freq := m.freq c

end Mechanism

/-- At zoom we can make a mast with various markers. -/
structure Sim extends Mechanism K where
  tile : Warm K → K → K4 → KC

def Sim.mast (m : Sim) (c : Warm K) (M : Bool → Paint K) : Mast where
  mark := m.both c M
  tile := m.tile c

/-! ## Guarantees on one window -/

/-- How the push reads paint. -/
structure PushLaw (m : Mechanism K) (w : Window K) (L : Paint K) : Prop where
  bound (x) : m.push w L x ∈ Set.Icc 0 1
  lit {a} : 0 < L a → m.push w L (w.pos a) = L a
  tagged {a} : w.Tagged a → m.push w L (w.pos a) = L a
  witness {x} : 0 < m.push w L x →
    ∃ a, w.pos a = x ∧ w.Tagged a ∧ m.push w L x = L a

/-- Guarantees at a snapshot. `d` is the renderer. -/
structure WindowOK (m : Mechanism K) (d : Mechanism ℝ) (w : Window K) : Prop where
  push {L} : Coats w L → PushLaw m w L
  share (j x) : m.share w j x ∈ Set.Icc 0 1
  tagged {j x} : 0 < m.share w j x → w.Tagged (m.back w j x)
  support {j x} : m.back w j x ≠ 0 → ∃ a, w.Tagged a ∧ w.pos a = x
  support_eq {j x} : m.back w j x ≠ 0 → ∃ a r, w.Tagged a ∧ w.pos a = x ∧
    r ∈ Set.Icc (0 : K) 1 ∧ m.back w j x = r • a
  pos_back {j x} : 0 < m.share w j x → w.pos (m.back w j x) = x
  chart {L} : CoatChart w L → (m.chart w L).Legal
  renders {q : Hy (Window ℝ)} {L} {l : Hy (Paint ℝ)} : w.Renders q → Models L l →
    (m.chart w L).Renders (d.chart q l)
  /-- Covariance under change of coordinates. -/
  cov {ψ : K4 → K4} {w' : Window K} : Function.Injective ψ →
    w'.tag = w.tag → (∀ a, w'.pos a = ψ (w.pos a)) →
    ∀ j x, m.back w' j (ψ x) = m.back w j x ∧ m.share w' j (ψ x) = m.share w j x

/-- Guarantees on a window family. -/
structure WindowWorks (m : Mechanism K) (d : Mechanism ℝ) (h : ℝ)
    (w : V → Window K) : Prop where
  snap (v) : WindowOK m d (w v)
  back (j) : UniformZ (10^4 * h) (fun z : V × K4 => m.back (w z.1) j z.2)
  share (j) : UniformZ (10^4 * h) (fun z : V × K4 => m.share (w z.1) j z.2)
  push {p L} : CoatWidth h p L →
    UniformZ p (fun z : V × K4 => m.push (w z.1) (L z.1) z.2)
  chart {p η L} : CoatQuality h p η w L → Chart.Quality p η (fun v => m.chart (w v) (L v))

  /-- Sharper width option, given cheaper conditioning on the window. -/
  sharp {e p η} {L : V → Paint K} :
    0 ≤ e → e ≤ h → (∀ {v a}, (w v).Tagged a → Window.Clear e w v a) →
    h + 10^3 * e ≤ p → UniformZ (p - 100 * e) (Function.uncurry L) →
    (∀ v, CoatChart (w v) (L v)) →
    0 ≤ η → (∀ {v a}, 0 < L v a → Window.Clear (η / 8) w v a) →
    Chart.Quality p η (fun v => m.chart (w v) (L v))

/-! ## Guarantees on tile windows -/

/-- At the union signal. -/
structure BothLaw (m : Mechanism K) (c : Warm K) (L : Bool → Paint K) : Prop where
  bound (x) : m.both c L x ∈ Set.Icc 0 1
  ge (i a) : L i a ≤ m.both c L ((c.window i).pos a)
  full {i a} : L i a = 1 → m.both c L ((c.window i).pos a) = 1
  witness {x} : 0 < m.both c L x →
    ∃ i a, (c.window i).pos a = x ∧ (c.window i).Tagged a ∧ m.both c L x ≤ 2 * L i a

/-- Tile formulas through a representative of an illuminated position. -/
structure Formula (m : Sim) (c : Warm K) (i : Bool) (a : Coord K) : Prop where
  freq (u) :
    dotProduct (m.freq c ((c.window i).pos a)) (difZ (c.window i).pos a u) =
      difZ (c.phase i) a.1 u.1
  tile {k} : IntK k →
    m.tile c k ((c.window i).pos a) = KC.wave (k * c.phase i a.1)

/-- Criterion to get a mast for the given stave: windows agree with
the wings for positions and phase, the sail is made with `f`, and
`M` markers sandwich between wing lights and flags. -/
structure Fits (m : Mechanism K) (c : Warm K) (f M : Bool → Paint K)
    (s : Stave K) : Prop where
  pos (i) : (c.window i).pos = (s.wing i).chart.pos
  phase (i l) : c.phase i l = Wing.sign i * (s.wing i).theta l
  chart (i) : (s.wing i).chart.Legal
  sail : s.sail = m.sail c f
  mark (i) : Coats (c.window i) (M i)
  flag {i a} : 0 < M i a → f i a = 1
  light {i a} : 0 < (s.wing i).chart.light a → M i a = 1

/-- Guarantees at a snapshot. -/
structure WarmOK (m : Sim) (d : Mechanism ℝ) (r : Gear) (c : Warm K)
    (f : Bool → Paint K) : Prop where
  window (i) : WindowOK m.toMechanism d (c.window i)
  both {L} : (∀ i, Coats (c.window i) (L i)) → BothLaw m.toMechanism c L
  flag : BothLaw m.toMechanism c f
  freq (x) : Price (-r.pitch - r.b) (m.freq c x)
  lit {i a} : 0 < f i a → Formula m c i a
  tagged {i a} : 0 < m.both c f ((c.window i).pos a) → (c.window i).Tagged a → Formula m c i a
  renders {q : Hy (Warm ℝ)} {g : Hy (Bool → Paint ℝ)} :
    c.Renders q → (∀ i, Models (f i) (g i)) →
    (m.sail c f).Renders (d.sail q g)
  /-- Covariance under affine position change. -/
  affine {A : Wing.M4} {b : K4} {c' : Warm K} :
    A.det ≠ 0 →
    (∀ i, (c'.window i).tag = (c.window i).tag) →
    (∀ i a, (c'.window i).pos a = A *ᵥ (c.window i).pos a + b) →
    c'.phase = c.phase →
    ∀ x,
      (∀ u, dotProduct (m.freq c' (A *ᵥ x + b)) (A *ᵥ u) = dotProduct (m.freq c x) u) ∧
      ∀ k, m.tile c' k (A *ᵥ x + b) = m.tile c k x

  mast {s M} : Fits m.toMechanism c f M s → (m.mast c M).Legal r s

/-- Guarantees for a family. For `Sail.Legal`, the caller still has
the symbol test on bright flag (use `WarmOK.flag` for the flag signal
and `lit` to compute the frequency). -/
structure WarmWorks (m : Sim) (d : Mechanism ℝ) (h : ℝ) (r : Gear)
    (c : V → Warm K) (f : V → Bool → Paint K) : Prop where
  snap (v) : WarmOK m d r (c v) (f v)
  both {p} {L : V → Bool → Paint K} : (∀ i, CoatWidth h p (fun v => L v i)) →
    UniformZ p (fun z : V × K4 => m.both (c z.1) (L z.1) z.2)
  flag : UniformZ r.b (fun z : V × K4 => m.both (c z.1) (f z.1) z.2)
  freq : UniformZ r.b (fun z : V × K4 => m.freq (c z.1) z.2)
  tile {k} : r.Freq k → UniformZ (r.pitch + 4 * r.b + r.cap)
    (fun z : V × K4 => m.tile (c z.1) k z.2)

  mast {s} {M : V → Bool → Paint K} :
    (∀ i, CoatWidth h r.b (fun v => M v i)) →
    (∀ v, Fits m.toMechanism (c v) (f v) (M v) (s v)) →
    Mast.Quality r s (fun v => m.mast (c v) (M v))

/-! ## Contract -/

structure Guarantees (m : Sim) (d : Mechanism ℝ) : Prop where
  window {h} {σ : Type} [Finite σ] {w : (σ → K) → Window K} :
    Window.Quality h w → WindowWorks m.toMechanism d h w
  warm {h r} {σ : Type} [Finite σ] {c : (σ → K) → Warm K} {f} :
    Warm.Quality h r c f → WarmWorks m d h r c f

structure Apparatus where
  renderer : Mechanism ℝ
  sim [Zoom] : Sim

private def trivialMechanism (A : Type) [Zero A] : Mechanism A :=
  ⟨0, 0, 0⟩

instance : Nonempty Apparatus :=
  ⟨⟨trivialMechanism _, ⟨trivialMechanism _, 0⟩⟩⟩

def Works (a : Apparatus) : Prop :=
  ∀ [Zoom], Guarantees a.sim a.renderer

/-- Hammock construction. -/
class Theory : Prop where
  create : ∃ a, Works a

@[no_expose] def apparatus : Apparatus := Classical.epsilon Works

/-- Mechanism at zoom. -/
def hammock : Sim := apparatus.sim

/-- Renderer. -/
def renderer : Mechanism ℝ := apparatus.renderer

theorem valid [Theory] : Guarantees hammock renderer :=
  (show Works apparatus from Classical.epsilon_spec Theory.create)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Hammock
