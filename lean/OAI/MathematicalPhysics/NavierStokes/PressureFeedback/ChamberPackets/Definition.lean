module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Setup
public import OAI.Analysis.Calculus.JetBounds.Holder
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector

/-! ## Spatial Hölder bounds -/

section

variable {X E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial E bound on `s`: jet through order `k` (weight `r^i/i!`) and
1/2-Hölder of that jet (in units `r`), with `r = 1/p.V`. -/
abbrev EOn (p : CostBounds) (k : ℕ) (f : X → E) (s : Set X) (A : ℝ) :=
  HolderJetOn k (1 / 2) p.V⁻¹ f s A

/-- Spatial E bound. -/
abbrev Sharp (p : CostBounds) (k : ℕ) (f : X → E) (A : ℝ) :=
  EOn p k f univ A

/-- Spacetime field with E bound. Uniform for all real times;
used even when judging equations on a bounded interval. -/
structure Strong (p : CostBounds) (k : ℕ) (f : ℝ → X → E) (A : ℝ) : Prop where
  good : Good f
  sharp (t : ℝ) : Sharp p k (f t) A

def gdir (v : X) (f : X → E) (x : X) : E := fderiv ℝ f x v

/-- Derivatives along a string of constant generators. List head is outermost. -/
def gdirs {ι : Type*} (g : ι → X) (l : List ι) (f : X → E) : X → E :=
  l.foldr (fun i => gdir (g i)) f

end

/-- Section at fixed parameter. -/
def slice {X B E : Type*} (f : X × B → E) (b : B) (x : X) : E :=
  f (x, b)

/-- Quantitative core (QC) bound: factorial allowance in the
number of constant-generator derivatives (through `n`), on top
of spatial E with its own order `k`. `X` spatial, `B` auxiliary
(e.g. angle offsets). Both `s` and `d` restrict where we take
measurements, **not** where we compute derivatives or require
smoothness. -/
structure QC (p : CostBounds) (k n : ℕ) {X B E ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ι → X × B) (f : X × B → E) (s : Set X) (d : Set B) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  smooth : ContDiff ℝ ∞ f
  bound (l : List ι) (hl : l.length ≤ n) (b : B) (hb : b ∈ d) :
    EOn p k (slice (gdirs g l f) b) s (l.length.factorial * A)

/-! ## Flat-angle coordinates -/

abbrev AngIdx := Fin 19
abbrev Ang := AngIdx → ℝ

/-- Flat core coordinates (two horizontal, one vertical) paired
with angle offsets. The offsets are additive shifts of the phases,
not the angles with the carrier already added. -/
abbrev World := R3 × Ang

-- Optional instance caching, as in FastVector.
-- Clients can `open scoped FastNormed FastVector FastPacket`.
namespace FastPacket

cached_group high + 1 Ang
cached_action high + 1 ℝ Ang
cached_instances high + 1 Ang [] [CompleteSpace, FiniteDimensional ℝ]

cached_group high + 1 World
cached_action high + 1 ℝ World
cached_instances high + 1 World [] [CompleteSpace, FiniteDimensional ℝ]

end FastPacket

open scoped FastPacket

/-- Last angle (the "probe"): only angle singled out for Fourier weights. -/
def probe : AngIdx := 18
def finalPlane : AngIdx := 17

/-- Period one in every angle. -/
def Cyclic {E : Type*} (f : World → E) : Prop :=
  ∀ (x : R3) (b b' : Ang), (∀ i, ∃ n : ℤ, b i = b' i + n) → f (x, b) = f (x, b')

/-- Supported within `U` in flat labels. -/
def Lives {E : Type*} [Zero E] (f : World → E) (U : Set R3) : Prop :=
  ∀ x, x ∉ U → ∀ b, f (x, b) = 0

/-- Angles allowed only within `U` in flat labels. -/
def Zoned {E : Type*} (f : World → E) (U : Set R3) : Prop :=
  ∀ x, x ∉ U → ∀ b b', f (x, b) = f (x, b')

/-- Strip centered at height `z`. -/
def strip (p : CostBounds) (z : ℝ) : Set R3 := {x | |x 2 - z| ≤ 100 * p.V⁻¹}

abbrev Gen := Fin 2 ⊕ AngIdx

namespace CostBounds

variable (p : CostBounds)

/-- Radius for compensated horizontal derivatives. -/
def rx := (p.κ ^ (0.994 : ℝ))⁻¹

/-- Radius for pure angular derivatives. -/
def ra (i : AngIdx) :=
  if i = probe then (p.a 700.1)⁻¹ else if i = finalPlane then (p.a 796)⁻¹ else p.rx

/-- Level step for masks. -/
def tick := (p.S ^ 50)⁻¹

end CostBounds

/-! ## Probe modes -/

section

def cosine (m : ℕ) (s : ℝ) : ℝ := Real.cos (Real.pi * 2 * m * s)

def probeKernel (m : ℕ) (s : ℝ) : ℝ := if m = 0 then 1 else 2 * cosine m s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def probeShift (s : ℝ) (v : World) : World :=
  (v.1, v.2 + Pi.single probe s)

/-- Real probe mode projection (both signs). Frequency zero is
the mean in the probe offset. -/
def mode (m : ℕ) (f : World → E) (v : World) : E :=
  ∫ s in (0 : ℝ)..1, probeKernel m s • f (probeShift s v)

def lowPass (N : ℕ) (f : World → E) (v : World) : E :=
  ∑ m ∈ Finset.range (N + 1), mode m f v

/-- In-band test for continuous periodic data: only probe harmonics `0, …, N`, counting a pair of
opposite frequencies as one mode. -/
def Through (N : ℕ) (f : World → E) : Prop := lowPass N f = f

end

/-- Probe weight as a function of time, central height, mode number. -/
abbrev Weight := ℝ → ℝ → ℕ → ℝ

/-! ## Setup geometry -/

/-- A nested closed set with smooth cutoff at each level. -/
structure Nest where
  zone : ℝ → Set R3
  cut : ℝ → R3 → ℝ

instance : CoeFun Nest (fun _ => ℝ → Set R3) := ⟨Nest.zone⟩

/-- Levels 0 to 1000 used for nests. -/
def levels := Icc (0 : ℝ) 1000

/-- Static data: flat core geometry, angular QC and solver
weights. One camera through a number of residual iterations. -/
structure Camera (p : CostBounds) where
  /-- Core collars. -/
  C : Nest
  /-- Active angular. -/
  A : Nest
  /-- Active quiet. -/
  B : Nest
  /-- Wide angular (cylinders over a set of heights). -/
  W : Nest
  /-- Chart from flat labels to wall labels. -/
  e : R3 → R3
  /-- Back from wall to flat. -/
  h : R3 → R3
  /-- Cutoff in wall labels through chart. -/
  edge : R3 → ℝ
  /-- Wall radius parameter. -/
  radius : ℝ
  lanes : ℕ
  /-- Orientation lane at a given height. -/
  lane : ℝ → Fin lanes
  /-- Frequencies. -/
  K : AngIdx → ℝ
  /-- Carrier phases in lane d use this linear functional on
  horizontals. -/
  axis : Fin lanes → R3 →L[ℝ] ℝ
  /-- Weight as a function of tier. -/
  w : Fin 6 → Weight

variable {p : CostBounds}

namespace Camera

abbrev wall (c : Camera p) : Wall := ⟨c.radius⟩

/-- Change in carrier phases (in cycles) for a horizontal displacement. -/
def phase (c : Camera p) (d : Fin c.lanes) (v : R3) : Ang :=
  fun i => c.K i * c.axis d v

/-- QC generators: compensated horizontal (preserving offsets plus
carrier), and pure angle-offset. Already scaled by
`p.rx` and `p.ra` respectively. -/
def gen (c : Camera p) (d : Fin c.lanes) : Gen → World
  | .inl j =>
    let v := p.rx • (unitVec j.castSucc : R3)
    (v, -c.phase d v)
  | .inr i => (0, Pi.single i (p.ra i))

/-- Push from flat to wall with edge taper. -/
def push (c : Camera p) {E : Type*} [SMul ℝ E] (f : R3 → E) (x : R3) : E :=
  c.edge x • f (c.h x)

end Camera

/-! ## Packet -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solver QC bound at fixed time, in the flat-plus-offset
coordinates. Strip-by-strip because horizontal carriers vary
with lane. Always freeze generators for each strip, even where
its lane need not extend throughout (angular dependence can be
forbidden separately in such regions). -/
def Ultra (c : Camera p) (k : ℕ) (f : World → E) (A : ℝ) : Prop :=
  ∀ z, QC p k p.T (c.gen (c.lane z)) f (strip p z) univ A

/-- Offsets trivial (constant dependence). -/
def blank (f : R3 → E) (v : World) : E := f v.1

/-- Probe-weighted E bound. -/
def Priced (p : CostBounds) (k : ℕ) (w : ℝ → ℕ → ℝ) (f : World → E) (B : ℝ) : Prop :=
  ∀ z m b, EOn p k (slice (mode m f) b) (strip p z) (B / w z m)

/-- Core packet with sharp bound `B` (probe-weighted, measured
mode-by-mode) and QC bound `A` (possibly much larger). Frequencies
`0` through `N` in the last angle. By default, no rule on support
or regions permitting angular dependence. -/
structure Packet (c : Camera p) (k : ℕ) (w : Weight) (N : ℕ) (f : ℝ → World → E)
    (B A : ℝ) : Prop where
  nonneg : 0 ≤ B
  good : Good f
  cyclic (t : ℝ) : Cyclic (f t)
  through (t : ℝ) : Through N (f t)
  priced (t : ℝ) : Priced p k (w t) (f t) B
  ultra (t : ℝ) : Ultra c k (f t) A

end

/-! ## Soft ball -/

/-- Parameters to weaken ball bounds without changing the
geometry or PDE. Increase `loss` in [0,1] to let in larger raw
errors, shrink the region demanding the core representation,
and widen the region allowing angular oscillation. Increase
`tier` (0…5) to weaken probe weights and the degree penalty
(used more rarely; for interpolation). -/
structure Slot where
  tier : Fin 6
  loss : ℝ

def Slot.Ok (s : Slot) : Prop := s.loss ∈ Icc (0 : ℝ) 1

instance : Preorder Slot :=
  Preorder.lift (fun s => (s.tier, s.loss))

instance : Zero Slot := ⟨⟨0, 0⟩⟩

namespace Slot

/-- Exponential tolerance for raw errors. -/
def eps (s : Slot) (p : CostBounds) : ℝ :=
  Real.exp (-((2 - s.loss) * p.S ^ (1.13 : ℝ)))

def price (s : Slot) : ℝ := (0.00001 : ℝ) ^ (s.tier : ℕ)

/-- Discount for degree `a`. -/
def discount (s : Slot) (a : ℝ) : ℝ := Real.exp (-s.price * a)

/-- Ext atoms forbidden here. `C` level 100-loss. -/
def core (s : Slot) (c : Camera p) : Set R3 := c.C (100 - s.loss)

/-- Wide angle region. `W` level 100+loss. -/
def wide (s : Slot) (c : Camera p) : Set R3 := c.W (100 + s.loss)

end Slot

/-- QC inflation factor at degree `a`. -/
def CostBounds.infl (p : CostBounds) (a : ℝ) : ℝ := Real.exp ((a + 1) * p.S ^ 10)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The soft ball. Used for `s.Ok`. A field `f` (in wall labels) has
cost `B` if generated by finite sums from:

* a raw error small in E (pay an exponential penalty),
* an exterior term away from the core (pay only its E cost), or
* an exact core term at some degree `a` (charge the sharp cost times
  an exponential in `a`; allow QC cost inflated much faster in `a`).

For that third atom, use the zero-offset section, pushed from flat
to wall. Keep support and angular zoning restrictions on the whole
packet for **all** offsets, including away from that section. -/
inductive Ball (c : Camera p) (k : ℕ) (s : Slot) : (ℝ → R3 → E) → ℝ → Prop
  | bad {f B} (hf : Strong p k f (s.eps p * B)) : Ball c k s f B
  | ext {f B} (hf : Strong p k f B)
      (hvan : ∀ x ∈ s.core c, ∀ᶠ y in 𝓝 (c.e x), ∀ t, f t y = 0) : Ball c k s f B
  | core {g : ℝ → World → E} {B} (a : ℝ) (ha : 0 ≤ a)
      (hg : Packet c k (c.w s.tier) p.M g (s.discount a * B) (p.infl a * B))
      (hlive : ∀ t, Lives (g t) (c.C 200))
      (hzone : ∀ t, Zoned (g t) (s.wide c)) :
      Ball c k s (fun t => c.push (slice (g t) 0)) B
  | add {f g A B} (hf : Ball c k s f A) (hg : Ball c k s g B) :
      Ball c k s (fun t x => f t x + g t x) (A + B)

end

/-- Soft ball with one more order in E; and the unscaled first
spatial derivative has an ordinary ball bound. (The higher E
order by itself concerns a derivative scaled down by `p.V`.) -/
structure PlusBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Camera p) (k : ℕ) (s : Slot) (f : ℝ → R3 → E) (B : ℝ) : Prop where
  scaled : Ball c (k + 1) s f B
  grad : Ball c k s (fun t => fderiv ℝ (f t)) B

/-! ## Camera requirements -/

/-- Product weight, decreasing through time. -/
structure Subrate (w : Weight) : Prop where
  one_le (t z m) : 1 ≤ w t z m
  zero (t z) : w t z 0 = 1
  add (t z m n) : w t z (m + n) ≤ w t z m * w t z n
  sub (t z m n) : w t z (m - n) ≤ w t z m * w t z n
  time {t s : ℝ} (ht : t ≤ s) (z m) : w s z m ≤ w t z m

/-- Quantitative properties needed of a nest and its cutoff.
The cutoff at level i equals 1 through i, and vanishes past i+tick. -/
structure Nest.Ok (c : Camera p) (m : Nest) : Prop where
  mono : Monotone m.zone
  closed (i) : IsClosed (m i)
  margin {i} (hi : i ∈ levels) {x} (hx : x ∈ m i) :
    Metric.closedBall x (p.a 814)⁻¹ ⊆ m (i + p.tick)
  mem {i} (hi : i ∈ levels) (x) : m.cut i x ∈ Icc (0 : ℝ) 1
  one {i} (hi : i ∈ levels) {x} (hx : x ∈ m i) : m.cut i =ᶠ[𝓝 x] fun _ => 1
  supp {i} (hi : i ∈ levels) : Function.support (m.cut i) ⊆ m (i + p.tick)
  ultra {i} (hi : i ∈ levels) : Ultra c 400 (blank (m.cut i)) (p.a 815)
  grad {i} (hi : i ∈ levels) : Ultra c 400 (blank (fderiv ℝ (m.cut i))) (p.a 815)

/-- Probe weight requirements; `p.M` the solver cutoff. Above
the cutoff, weights are prohibitively high. Also require local
comparability in height at moderate frequencies, and even strict
constancy near active points in `A`. -/
structure Camera.WeightOK (c : Camera p) : Prop where
  law (i) : Subrate (c.w i)
  weaken {i j} (h : i ≤ j) (t z m) : c.w j t z m ≤ c.w i t z m
  discount {i j} (h : i < j) (t z m) : c.w j t z m ≤ c.w i t z m ^ (0.9999 : ℝ)
  high (i t z) {m} (hm : p.M < m) : p.x 1.14 ≤ c.w i t z m
  upper (i t z) {m} (hm : m ≤ 1000 * p.M) : c.w i t z m ≤ p.x 1.16
  near {z z'} (h : |z - z'| ≤ (p.a 814)⁻¹) (i t) {m} (hm : m ≤ 1000 * p.M) :
    c.w i t z m ≤ 2 * c.w i t z' m
  active {x} (hx : x ∈ c.A 1000) {z} (hz : |z - x 2| ≤ (p.a 811.99)⁻¹) (i t m) :
    c.w i t z m = c.w i t (x 2) m
  /-- More precise global cap, exposed to describe accepted launch data. -/
  tariff (i t z) (m : ℕ) :
    c.w i t z m ≤ p.G ^ (0.4551 * (Real.sqrt m + p.S ^ (-0.075 : ℝ) * m))

/-- Flat geometry, nests, carrier hierarchy and scale reserves.

* `C` core with two active regions: `A` angular, `B` quiet.
* `W` wider angular-permission cylinder (depending just on height),
  missing `B`. Around `W`, `lane` is locally constant with buffer. -/
structure Camera.FlatOk (c : Camera p) : Prop where
  lanes : c.lanes ≤ p.S
  axis (d) : ‖c.axis d‖ ≤ p.a 800
  axis_big (d) : ∃ j : Fin 2, (p.a 800)⁻¹ ≤ |c.axis d (unitVec j.castSucc)|
  K_big (i) : p.a 823 < |c.K i|
  K_le (i) : |c.K i| ≤ p.a 856
  gap {i j} (h : i < j) : p.a 701 * |c.K i| ≤ p.ra i * |c.K j|
  C : c.C.Ok c
  A : c.A.Ok c
  B : c.B.Ok c
  W : c.W.Ok c
  AC : c.A 1000 ⊆ c.C 0
  BC : c.B 1000 ⊆ c.C 0
  AW : c.A 1000 ⊆ c.W 0
  BW : Disjoint (c.B 1000) (c.W 1000)
  cylinder (i) {x y} (hx : x ∈ c.W i) (hy : y 2 = x 2) : y ∈ c.W i
  lane {x} (hx : x ∈ c.W 1000) {z} (hz : |z - x 2| ≤ (p.a 814)⁻¹) :
    c.lane z = c.lane (x 2)
  compact : IsCompact (c.C 1000)

/-- Coordinate chart from flat to wall labels. Both directions
extended globally; inverse identities only locally. -/
structure Camera.ChartOk (c : Camera p) : Prop where
  left : LeftInvOn c.h c.e (c.C 1000)
  right : LeftInvOn c.e c.h (Function.support c.edge)
  one {x} (hx : x ∈ c.C 1000) : c.edge (c.e x) = 1
  e : ContDiff ℝ ∞ c.e
  h : ContDiff ℝ ∞ c.h
  edge : ContDiff ℝ ∞ c.edge
  de : Sharp p 400 (fderiv ℝ c.e) (p.a 880)
  dh : Sharp p 400 (fderiv ℝ c.h) (p.a 880)
  edge_sharp : Sharp p 400 c.edge (p.a 880)
  radius : c.radius ∈ Icc (1 : ℝ) p.S
  inside {x} (hx : x ∈ c.C 1000) : ‖c.e x‖ ≤ 1.4 * c.radius

/-- Camera geometry and solver-weight requirements. Not an instance;
pass `hc : c.Ok` explicitly. -/
structure Camera.Ok (c : Camera p) : Prop extends c.FlatOk, c.ChartOk where
  weights : c.WeightOK

/-- Extra camera requirement for the wall differentiation rule.
Separate, to allow constructing the camera estimates before using
its soft-ball calculus to exhibit this condition. -/
def Camera.Jac (c : Camera p) : Prop :=
  Ball c 400 0 (fun _ => fderiv ℝ c.h) (p.a 880.8)

/-! Chart versus wall -/

namespace Camera.ChartOk

variable {c : Camera p} {x : R3} {q : ℝ}

theorem radius_pos (h : c.ChartOk) : 0 < c.radius := zero_lt_one.trans_le h.radius.1

theorem wall_pos (h : c.ChartOk) : 0 < c.wall.D := h.radius_pos

theorem inside_of_le (h : c.ChartOk) (hx : x ∈ c.C 1000) (hq : 1.4 ≤ q) :
    ‖c.e x‖ ≤ q * c.wall.D :=
  (h.inside hx).trans (mul_le_mul_of_nonneg_right hq h.radius_pos.le)

theorem inside_of_lt (h : c.ChartOk) (hx : x ∈ c.C 1000) (hq : 1.4 < q) :
    ‖c.e x‖ < q * c.wall.D :=
  (h.inside hx).trans_lt (mul_lt_mul_of_pos_right hq h.radius_pos)

end Camera.ChartOk

/-! Two bank comparisons used when setting up the packet calculus -/

namespace CostBounds

variable (p : CostBounds) [p.Ready]

theorem tick_le : p.tick ≤ 0.0001 := by
  have h : 2 ≤ p.S :=
    (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : (10 ^ 30 : ℕ) ≠ 0)).trans
      (Ready.high _ (by decide))
  exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h 50)).trans (by norm_num)

theorem tick_room {i j : ℝ} (h : i + 0.0001 ≤ j) : i + p.tick ≤ j :=
  (add_le_add le_rfl p.tick_le).trans h

theorem x_le_pow {q : ℚ} {n : ℕ} {a : ℝ} (hn : p.S ^ (q : ℝ) ≤ n) (ha : 3 ≤ a) :
    p.x q ≤ a ^ n := by
  calc
    _ ≤ Real.exp 1 ^ n := by rwa [Ready.x_eq, ← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans ha) _

end CostBounds

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
