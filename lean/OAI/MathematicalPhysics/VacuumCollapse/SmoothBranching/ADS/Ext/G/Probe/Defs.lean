module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.BellWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Deck

/-!
# Splitting the response

The hard solver is phrased using profiles (with angles). Here we define the fields on
spacetime itself (no angles) that should be extracted from its derivatives in
certain oriented wall-wave directions. In particular we describe

* a wave, its two leg responses, their wall interaction, and the soft conjugate interaction;
* a triad, the responses to singles and pairs, and what they combine to at cubic order.

The normalization uses *derivatives*, without factorials: e.g., with three independent
inputs our third derivative is exactly the coefficient of the product of the three variables.
This applies with complex inputs, by complex multilinear extension from real ones.
Thus with a single real part of a wave (times two, i.e. wave plus conjugate), the
quadratic response coming from charge zero doesn't need a factor of two.

Fields of the responses include:

* Yang-Mills and the metric it induces (`y`, `m`), in the wall collar
* a compact metric, its residual, and a covector (`g`, `E`, `ξ`)
* an optical solution and its residual (`a`, `O`).

All these can solve linear and higher variation equations, with Cauchy data described
only after collapsing the legs, i.e. adding up fields at the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open AxK
open scoped Matrix
open scoped FastInstances

variable [Zoom]

abbrev Reply (F : Type) :=
  (KV 4 → Paint F × Sq 4 F) ×
  (KV 4 → Sq 4 F × Sq 4 F × Col 4 F) ×
  (TS K → F × F)

namespace Reply

variable {F : Type} (u : Reply F)

abbrev y (x : KV 4) : Paint F := (u.1 x).1
abbrev m (x : KV 4) : Sq 4 F := (u.1 x).2
abbrev g (x : KV 4) : Sq 4 F := (u.2.1 x).1
abbrev E (x : KV 4) : Sq 4 F := (u.2.1 x).2.1
abbrev ξ (x : KV 4) : Col 4 F := (u.2.1 x).2.2
abbrev a (x : TS K) : F := (u.2.2 x).1
abbrev O (x : TS K) : F := (u.2.2 x).2
abbrev pair := (u.g,u.a)

end Reply

/-- Baseline fields in variations; also carrying the fixed optical target. -/
structure Base where
  y : KV 4 → Paint K
  g : KV 4 → Sq 4 K
  a : TS K → K
  hi : TS K → K

def nominal (d : Day) : Base := ⟨d.y,d.g,d.seed.a,d.seed.hi⟩

/-! ## Bulk equations -/

/-- Lower-order terms used in taking coefficients. -/
inductive Feed
/-- Single. -/
| none
/-- Pairwise (or mixed conjugate) interaction. -/
| bil (u v : Reply KC)
/-- Conjugate interaction, summed. -/
| gram (u : Bool → Reply KC)
/-- Cubic interaction (u = singles, v = pairs indexed by missing leaf). -/
| tri (u v : Fin 3 → Reply KC)
/-- Same, from two contributions. -/
| full (u v : Bool → Fin 3 → Reply KC)

namespace Feed

variable {X Y A B : Type} [Add X] [SMul K X] [Tint A X] [Hue X A] [Neg X]
  [AddCommGroup Y] [SMul K Y] [Prices Y] [Tint B Y] [Hue Y B]
  [AddCommGroup B]

/-- Cubic except for the term obtained by varying in the response
of order three. -/
def triple (f : X → Y) (x : X) (u v : Fin 3 → A) : B :=
  var3 f x (u 0) (u 1) (u 2) + ∑ i, var2 f x (u i) (v i)

/-- The coefficient on varying the input of `f`. -/
def coeff (p : Feed) (r : Reply KC) (pr : Reply KC → A) (f : X → Y) (x : X) : B :=
  let L := var1 f x (pr r)
  match p with
  | .none => L
  | .bil u v => L + var2 f x (pr u) (pr v)
  | .gram u => L + ∑ s, var2 f x (pr (u s)) (Tint.bar (pr (u s)))
  | .tri u v => L + triple f x (pr ∘ u) (pr ∘ v)
  | .full u v => L + ∑ s, triple f x (pr ∘ u s) (pr ∘ v s)

end Feed

structure Rows (d : Day) (b : Base) (u : Reply KC) (p : Feed) : Prop where
  wave : ∀ x ∈ Yard, p.coeff u Reply.y
    (fun y => d.seed.drum.wave d.seed.ink y x) b.y = 0
  fabric : ∀ x ∈ Yard, p.coeff u Reply.y
    (fun y => d.seed.drum.fabric y x) b.y = u.m x
  ein : ∀ x ∈ d.booth.Ice d.ret, p.coeff u Reply.g
    (fun g => WAction.B omega g x) b.g = u.E x
  opt : ∀ x ∈ d.booth.Reel d.ret, p.coeff u Reply.pair
    (fun v => d.booth.kl v.1 v.2 b.hi x) (b.g,b.a) = u.O x

/-! ## Slicing and regularity -/

/-- Gauge and residual slice, in a sector with a single pure hard charge.
`χ` denotes the radial cutoff used by the hard solver in prescribing
a wall stencil. -/
structure Single (d : Day) (χ : KV 4 → K) (u : Reply KC) : Prop where
  gauge : ∀ x ∈ d.booth.Ice d.ret,
    (u.g x - χ x • u.m x) *ᵥ Tint.wash (d.booth.T x) = 0
  jump : ∀ x ∈ d.booth.Ice d.ret,
    u.E x + Waves.jump (Tint.wash d.g) (Tint.wash d.booth.T) u.ξ x = 0
  opt : ∀ x ∈ d.booth.Reel d.ret, u.O x = 0

/-- Gauge and optical prescription in the completely soft sector. -/
structure Calm (d : Day) (χ : KV 4 → K) (u : Reply KC) : Prop where
  stencil : ∀ x ∈ d.booth.Ice d.ret, u.g x = χ x • u.m x
  gauge : ∀ x ∈ d.booth.Ice d.ret, u.ξ x = 0
  opt : ∀ x ∈ d.booth.Reel d.ret, u.a x = 0

/-- Width after removing phases: narrower for a guest response because of the active hard
frequencies underneath. -/
inductive Band | solo | guest | raw

def Band.rate : Band → ℝ
  | .solo => 3 * σG
  | .guest => 100
  | .raw => 100 * HG

def Band.space (b : Band) (D : Set (KV 4)) : Mesh (KV 4) :=
  match b with
  | .solo => .wall b.rate D
  | _ => .disc b.rate D

structure Rolls (d : Day) (b : Band) (p : ℝ) (u : Reply KC) : Prop where
  wall : Fringe (b.space Yard).pad p u.1
  ice : Fringe (b.space (d.booth.Ice d.ret)).pad p u.2.1
  reel : Fringe (Mesh.disc b.rate (d.booth.Reel d.ret)).pad p u.2.2

/-- Basic regularity, symmetry and wall conditions. -/
structure Decent (d : Day) (p : ℝ) (u : Reply KC) : Prop where
  raw : Rolls d .raw p u
  wall : TilesOn d.booth.trueSpace Yard u.1
  ice : TilesOn d.booth.trueSpace (d.booth.Ice d.ret) u.2.1
  reel : TilesOn d.booth.trueOpt (d.booth.Reel d.ret) u.2.2
  skew : ∀ x ∈ Yard, Drum.skew (u.y x) = u.y x
  symm : ∀ x ∈ d.booth.Ice d.ret, (u.g x).IsSymm ∧ (u.E x).IsSymm
  foam : ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam (1/4) →
    u.g x = u.m x ∧ u.E x = 0 ∧ u.ξ x = 0

def strip (d : Day) (φ : KV 4 → K) (u : Reply KC) : Reply KC :=
  (fun x => KC.wave (-φ x) • u.1 x,
   fun x => KC.wave (-φ x) • u.2.1 x,
   fun x => KC.wave (-φ (d.booth.seat x)) • u.2.2 x)

def Window (d : Day) (j : K) (legs : Set Bool) (x : KV 4) : Prop :=
  ∀ s ∈ legs, d.booth.Opal j 0.45 (d.pencil.q s x)

/-- Component with hard phase: its regularity, equations and support. -/
structure Hard (d : Day) (b : Base) (c : Band) (j : K)
    (p : ℝ) (legs : Set Bool) (φ : KV 4 → K) (u : Reply KC) (w : Feed) : Prop where
  decent : Decent d p u
  rows : Rows d b u w
  stripped : Rolls d c p (strip d φ u)
  wall : ∀ x ∈ Yard, ¬ Window d j legs x → u.1 x = 0
  ice : ∀ x ∈ d.booth.Ice d.ret, ¬ Window d j legs x → u.2.1 x = 0
  reel : ∀ x ∈ d.booth.Reel d.ret, ¬ Window d j legs (d.booth.seat x) → u.2.2 x = 0

/-- Soft component. -/
structure Soft (d : Day) (b : Base) (c : Band) (p : ℝ)
    (u : Reply KC) (w : Feed) : Prop where
  decent : Decent d p u
  rows : Rows d b u w
  regular : Rolls d c p u

/-! ## Quadratic conjugate interactions -/

/-- Two legs of a wave and the components of their conjugate interaction.
`cross` is the component at the phase of the true leg minus the phase of
the false leg. -/
structure Doublet where
  leg : Bool → Reply KC
  cross : Reply KC
  soft : Reply K

/-- First-order conditions; `w` is the wall potential. -/
structure First (d : Day) (b : Base) (χ : KV 4 → K)
    (c : Band) (j : K) (p : ℝ) (φ : Bool → KV 4 → K)
    (w : KV 4 → Potential KC) (a : Bool → Reply KC) : Prop where
  hard (s) : Hard d b c j p {s} (φ s) (a s) .none
  single (s) : Single d χ (a s)
  collapse : ∀ x, z x = 0 →
    Cache.traceZ (a true).y x + Cache.traceZ (a false).y x =
      (0, tint (fun f => d.seed.drum.initial 0 f x) w)

/-- Quadratic conditions. Besides the variation equations, note the
Cauchy condition in which the `cross` term enters. -/
structure Doublet.Book (d : Day) (b : Base) (χ : KV 4 → K)
    (c : Band) (j : K) (p : ℝ) (φ : Bool → KV 4 → K)
    (w : KV 4 → Potential KC) (r : Doublet) : Prop where
  first : First d b χ c j p φ w r.leg
  cross : Hard d b c j (2*p) Set.univ (φ true - φ false) r.cross
    (.bil (r.leg true) (Tint.bar (r.leg false)))
  soft : Soft d b c (2*p) (Tint.wash r.soft) (.gram r.leg)
  collapse : ∀ x, z x = 0 →
    Cache.traceZ r.soft.y x + (2 : K) • Tint.re (Cache.traceZ r.cross.y x) = 0

/-! ## Cubic interactions -/

/-- Responses for a triad whose charges sum to zero.

* `leg i s`: leaf `i`, leg `s`.
* `pair i s t`: leaf `i+1` on leg `s` and leaf `i+2` on leg `t`.
* `mixed i s`: leaf `i` on leg `s` and the other two on the opposite leg.
* `soft`: all three leaves, charge zero on both legs. -/
structure Triad where
  leg : Fin 3 → Bool → Reply KC
  pair : Fin 3 → Bool → Bool → Reply KC
  mixed : Fin 3 → Bool → Reply KC
  soft : Reply KC

namespace Triad

def softFeed (r : Triad) : Feed :=
  .full (fun s i => r.leg i s) (fun s i => r.pair i s s)

def split (i : Fin 3) (s : Bool) (j : Fin 3) : Bool :=
  if j = i then s else !s

def mixedFeed (r : Triad) (i : Fin 3) (s : Bool) : Feed :=
  .tri (fun j => r.leg j (split i s j))
    (fun j => r.pair j (split i s (j+1)) (split i s (j+2)))

/-- Extra wall statement for singles: stress tensor as cubic metric coefficient.
We write this for `m`; it agrees with `g` in a wall collar. -/
def Stress (d : Day) (w : KV 4 → Potential KC) (a : Bool → Reply KC) : Prop :=
  ∀ x, z x = 0 → ∀ n ≤ 3,
    iterZ n ((a true).m + (a false).m) x (fun _ => -dr x) =
      if n = 3 then (6 : K) • tint (fun f => Wall.stress d.seed.drum 0 f x) w
      else 0

/-- Equations satisfied by responses on a triad.
For a term with two leaves on a leg we use a phase given by
*negative* the remaining leaf's phase (so the refocusing in
the regularity test need not involve a beat phase between the two inputs).
This is on a single aperture. -/
structure Book (d : Day) (χ : KV 4 → K) (j : K) (p : ℝ)
    (φ : Fin 3 → Bool → KV 4 → K)
    (w : Fin 3 → KV 4 → Potential KC) (r : Triad) : Prop where
  first (i) : First d (nominal d) χ .solo j p (φ i) (w i) (r.leg i)
  stress (i) : Stress d (w i) (r.leg i)
  pair (i s t) : Hard d (nominal d) .solo j (2*p) {s,t}
    (if s=t then -φ i s else φ (i+1) s + φ (i+2) t)
    (r.pair i s t) (.bil (r.leg (i+1) s) (r.leg (i+2) t))
  pure (i s) : Single d χ (r.pair i s s)
  collapsePair (i) : ∀ x, z x = 0 →
    ∑ s, ∑ t, Cache.traceZ (r.pair i s t).y x = 0
  mixed (i s) : Hard d (nominal d) .solo j (3*p) Set.univ
    (φ i s - φ i (!s)) (r.mixed i s) (r.mixedFeed i s)
  soft : Soft d (nominal d) .solo (3*p) r.soft r.softFeed
  calm : Calm d χ r.soft
  collapse : ∀ x, z x = 0 →
    Cache.traceZ r.soft.y x + ∑ i, ∑ s, Cache.traceZ (r.mixed i s).y x = 0

end Triad

/-! ## Families -/

variable {I I₀ : Type} [Reps I I₀]

structure Reply.Lift {F F₀ : Type} [Reps F F₀]
    (d : Day) (Q : Set I) (u : I → Reply F) : Prop where
  wall : LiftsOn (fun z => (u z.1).1 z.2) (Q ×ˢ Yard)
  ice : LiftsOn (fun z => (u z.1).2.1 z.2) (Q ×ˢ d.booth.Ice d.ret)
  reel : LiftsOn (fun z => (u z.1).2.2 z.2) (Q ×ˢ d.booth.Reel d.ret)

structure Doublet.Lift (d : Day) (Q : Set I) (r : I → Doublet) : Prop where
  leg (s) : Reply.Lift d Q (fun l => (r l).leg s)
  cross : Reply.Lift d Q (fun l => (r l).cross)
  soft : Reply.Lift d Q (fun l => (r l).soft)

structure Triad.Lift (d : Day) (Q : Set I) (r : I → Triad) : Prop where
  leg (i s) : Reply.Lift d Q (fun l => (r l).leg i s)
  pair (i s t) : Reply.Lift d Q (fun l => (r l).pair i s t)
  mixed (i s) : Reply.Lift d Q (fun l => (r l).mixed i s)
  soft : Reply.Lift d Q (fun l => (r l).soft)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe
