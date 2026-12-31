module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.FavorPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Wall sleeves and trench assembly contract

On each of the two lanes of the wall (`Copy`) we place a sleeve
with an aperture valuation. It reads the clearance from both
angle sides and also from course termini. See `Paint` here
for how the sleeve is painted, including aprons for the
renewal overlaps and eyes for the sweep panels. See `Address`
for the seals (angle and time readouts) on the two halves
of the lane. We also supply a service for passing through
the lane: the trenches used for pole crossings.

This file defines both builders. We give a contract (`Teapot`)
with geometry of correct readout and some services, and
derive consequences for how our markings work near the wall.
In particular:
* `Cup.Hot.valuation`, `.lo_germ`, `.hi_germ` for pricing by
  depths, especially a single lip depth;
* `Tea.drift_ratio` for changing stage cheaply enough;
* `Envelope.key` for entering the wall in the `Wallet`.

See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Valuations and exposure markers for the wall

Local formulas for a sleeve (`Facet.Low`), and their compatibility
with zoom and rendering. Take readings of angle and time as given; we
use their exact values in a course chart within certain limits.
See `Wall.Course` and ADS `rgeo`, `rattach`.

Depth on the working zone is locally a *single* angle offset,
with one or the other sign; we'll be arranging to use the lower
offset at upper exposed shoulders. So the same reported angle map
can be used to construct sweep panels too. We use nonsmooth cutoffs
(will actually be thresholds in halo sense) for what counts as
visible, while keeping the angle itself, and using its raw derivatives
regardless of visibility; compare `Render`.
-/

section
open scoped KArith
open ZoomCalc Ultra Set

namespace Paint
open scoped ZoomCalc.ZRead

/-- (Mark, angle, angular time). -/
abbrev Readout (A : Type) := A × A × A

structure Gauge (A : Type) where
  /-- Lateral scale. -/
  p : A
  /-- Polar radial scale. -/
  ep : A
  /-- Physical photon width. -/
  s : A
  /-- Retreat width. -/
  w : A
  /-- Window for testing visibility. -/
  flare : A

section

variable {A : Type} [Field A] [LinearOrder A] [Ops A]
variable (g : Gauge A) (c : Copy)

def lo (q : Readout A) := q.2.1 - low g.p c
def hi (q : Readout A) := high g.p c - q.2.1

def depth (q : Readout A) : A :=
  min (min (lo g c q) (hi g c q)) (min (1.14 - |q.2.2|) (q.1 - 0.2))

/-- Placement score: 0 already means 50 widths deep; vary the threshold for margins. -/
def score (q : Readout A) : A :=
  min 30 (max (-70) (depth g c q / g.w - 50))

/-- Find the outgoing low lip for radial sweeps. This is a panel
marker, not a placement score: we light up even out to scale `flare`,
and don't retreat by the width. -/
def eye (P : Panel) (q : Readout A) : A :=
  if c = .minus ∧ P = .wide then
    let a := 2 - 2 * (|lo g c q| / g.flare)
    let b := q.2.2 / g.ep - 1
    let e := 1000 * (1.135 - q.2.2)
    let m := 2 * (q.1 - 0.2)
    max 0 (min 1 (min (min a b) (min e m)))
  else 0

/-- Clipped radial vector. -/
def sight (x : Pt A) : Pt A :=
  let z := fun i : Fin 3 => x i.succ
  (max 1 (Ops.sqrt (z ⬝ᵥ z)))⁻¹ • (Fin.cons 0 z : Pt A)

def clamp (u : A) := min u (-(g.p^6) / g.s)

/-- Radially normalized angle normal (where used). We clip
the denominator since we have no interest in readings in cases
of poor radial sensitivity. -/
def needle (x : Pt A) (d : Pt A → A) : Pt A :=
  fun i => d (Pi.single i 1) / clamp g (d (sight x))

def write (q : Pt A → Readout A) (d : Pt A → Pt A → A) : Sleeve A where
  val _ x := score g c (q x)
  apron x := score g c (q x)
  panel P := {
    depth x := lo g c (q x)
    retreat _ := g.w
    eye x := eye g c P (q x)
    normal x := needle g x (d x)
  }

end

def raw (g : Gauge ℝ) (c : Copy) (q : Pt ℝ → Readout ℝ) (τ : ℝ) : Sleeve ℝ :=
  write g c q (Render.difZ τ (fun x => lo g c (q x)))

variable [Zoom]

def ink (g : Gauge K) (c : Copy) (q : Pt K → Readout K) : Sleeve K :=
  write g c q (fun x v => difZ (fun y => lo g c (q y)) x v)

/-! ## Sizes, support -/

structure Fine (g : Gauge K) : Prop where
  pos : 0 < g.p
  tiny : g.p ≤ 0.0001
  ep : 0 < g.ep
  s : 0 < g.s
  w : 0 < g.w
  thick : g.w ≤ g.p^2
  flare : 0 < g.flare
  small : g.flare ≤ g.p^2

variable (g : Gauge K) (c : Copy) (q : Readout K)

theorem score_mem : score g c q ∈ Icc (-70) 30 :=
  ⟨le_min (by karith) (le_max_left _ _), min_le_left _ _⟩

theorem eye_mem (P) : eye g c P q ∈ Icc 0 1 := by
  unfold eye
  split
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem sight_eq {x : Pt K} (h : 1 ≤ Room.Zones.radius x) : sight x = Room.Zones.ray x := by
  change (max 1 (Room.Zones.radius x))⁻¹ • _ = _
  rw [max_eq_right h]
  rfl

namespace Fine
variable {g c q} (h : Fine g)
include h

theorem thin : g.p^2 ≤ 0.0001 * g.p := by
  karith [mul_le_mul_of_nonneg_right h.tiny h.pos.le]

theorem low_mem (c : Copy) : low g.p c ∈ Icc (0.25*g.p) (0.251*g.p) := by
  have a : g.p^18 ≤ g.p^2 :=
    pow_le_pow_of_le_one h.pos.le (by karith [h.tiny]) (by decide)
  unfold low
  split <;> constructor <;> karith [pow_nonneg h.pos.le 18, a, h.thin, h.pos]

theorem high_mem (c : Copy) : high g.p c ∈ Icc g.p (1.001*g.p) := by
  have a : high g.p c = low g.p c + 0.75*g.p := by
    unfold low high
    karith
  rw [a]
  obtain ⟨b, d⟩ := h.low_mem c
  constructor <;> karith [b, d]

theorem awake (e : -70 < score g c q) :
    q.2.1 ∈ Icc (0.2*g.p) (1.05*g.p) ∧ |q.2.2| ≤ 1.15 ∧ 0.1 ≤ q.1 := by
  have m := (lt_max_iff.mp (lt_min_iff.mp e).2).resolve_left (lt_irrefl _)
  have f : -20*g.w ≤ depth g c q := (le_div_iff₀ h.w).mp (by karith [m])
  have l := (h.low_mem c).1
  have u := (h.high_mem c).2
  simp only [depth, le_min_iff, lo, hi] at f
  have a := h.thick.trans h.thin
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · karith [l, a, f.1.1, h.pos]
  · karith [u, a, f.1.2, h.pos]
  · karith [f.2.1, a, h.tiny]
  · karith [f.2.2, a, h.tiny]

theorem bright {P} (e : 0 < eye g c P q) :
    c = .minus ∧ P = .wide ∧
    q.2.1 ∈ Icc (0.2*g.p) (1.05*g.p) ∧
    q.2.2 ∈ Icc g.ep 1.135 ∧ |lo g c q| ≤ g.flare ∧ 0.1 ≤ q.1 := by
  unfold eye at e
  split at e <;> [rename_i k; exact absurd e (lt_irrefl _)]
  simp only [lt_max_iff, lt_self_iff_false, lt_min_iff, false_or] at e
  obtain ⟨-, ⟨a, b⟩, d, m⟩ := e
  have u : |lo g c q| ≤ g.flare := (div_le_one h.flare).mp (by karith [a])
  obtain ⟨x, y⟩ := abs_le.mp (u.trans (h.small.trans h.thin))
  unfold lo at x y
  refine ⟨k.1, k.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, u, ?_⟩
  · karith [x, (h.low_mem c).1, h.pos]
  · karith [y, (h.low_mem c).2, h.pos]
  · exact (one_le_div h.ep).mp (by karith [b])
  · karith [d]
  · karith [m]

theorem bright_core {q : Readout K} (a : 2 * |lo g .minus q| ≤ g.flare)
    (b : 2 * g.ep ≤ q.2.2) (d : q.2.2 ≤ 1.132) (m : q.1 = 1) :
    eye g .minus .wide q = 1 := by
  apply le_antisymm (eye_mem _ _ _ _).2
  rw [eye, ite_eq_left ⟨rfl, rfl⟩]
  refine le_max_of_le_right (le_min le_rfl (le_min (le_min ?_ ?_) (le_min ?_ ?_)))
  · rw [← mul_div_assoc]
    karith [(div_le_one h.flare).mpr a]
  · karith [(le_div_iff₀ h.ep).mpr b]
  · karith [d]
  · karith [m]

theorem two (c : Copy) (q : Readout K) :
    min (lo g c q) (hi g c q) ≤ 0.4*g.p := by
  have l := (h.low_mem c).1
  have u := (h.high_mem c).2
  by_contra! e
  obtain ⟨a, b⟩ := lt_min_iff.mp e
  unfold lo hi at *
  karith [a, b, l, u, h.pos]

theorem full (c : Copy) (m : q.1 = 1) :
    depth g c q = min (min (lo g c q) (hi g c q)) (1.14 - |q.2.2|) := by
  rw [depth, ← min_assoc, m]
  exact min_eq_left (min_le_of_left_le ((h.two _ _).trans (by karith [h.tiny])))

theorem sides (c : Copy) (m : q.1 = 1) (t : |q.2.2| ≤ 1.137) :
    depth g c q = min (lo g c q) (hi g c q) := by
  rw [h.full _ m]
  exact min_eq_left ((h.two _ _).trans (by karith [t, h.tiny]))

theorem side_lo (m : q.1 = 1) (t : |q.2.2| ≤ 1.137)
    (a : q.2.1 ≤ 0.5*g.p) (c : Copy) :
    depth g c q = lo g c q := by
  rw [h.sides _ m t]
  apply min_eq_left
  unfold lo hi
  karith [a, (h.low_mem c).1, (h.high_mem c).1, h.pos]

theorem side_hi (m : q.1 = 1) (t : |q.2.2| ≤ 1.137)
    (a : 0.7*g.p ≤ q.2.1) (c : Copy) :
    depth g c q = hi g c q := by
  rw [h.sides _ m t]
  apply min_eq_right
  unfold lo hi
  karith [a, (h.low_mem c).2, (h.high_mem c).2, h.pos]

theorem clamp_ne (u : K) : clamp g u ≠ 0 :=
  ne_of_lt (lt_of_le_of_lt (min_le_right _ _)
    (div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos h.pos _)) h.s))

end Fine

/-! ## Price through cutoffs -/

section
variable {T : ℝ} {x y z t : K}

private theorem high_abs (h : High T (x-y)) : High T (|x| - |y|) :=
  h.of_abs_le (abs_abs_sub_abs_le_abs_sub x y)

private theorem high_max_le (h : High T x) (k : High T y)
    (e : |z| ≤ max |x| |y|) : High T z :=
  (le_max_iff.mp e).elim h.of_abs_le k.of_abs_le

theorem high_min (h : High T (x-y)) (k : High T (z-t)) :
    High T (min x z - min y t) :=
  high_max_le h k (abs_min_sub_min_le_max ..)

theorem high_max (h : High T (x-y)) (k : High T (z-t)) :
    High T (max x z - max y t) :=
  high_max_le h k (abs_max_sub_max_le_max ..)

private theorem high_sub (h : High T (x-y)) (k : High T (z-t)) :
    High T ((x-z) - (y-t)) := by
  rw [sub_sub_sub_comm]
  exact h.sub k

private theorem high_pay (h : High T (x-y)) (k : Low T t) :
    High 0 (x/t - y/t) := by
  rw [← sub_div]
  simpa only [sub_self] using h.div k

private theorem high_times (h : Price 0 t) (k : High 0 (x-y)) :
    High 0 (t*x - t*y) := by
  rw [← mul_sub]
  simpa only [zero_add] using h.mul_high k

theorem high_same : High T (x-x) := by rw [sub_self]; exact High.zero

variable {a b : Readout K}

theorem high_lo (h : High T (a - b)) : High T (lo g c a - lo g c b) :=
  high_sub h.snd.fst high_same

theorem high_hi (h : High T (a - b)) : High T (hi g c a - hi g c b) :=
  high_sub high_same h.snd.fst

theorem high_depth (h : High T (a - b)) : High T (depth g c a - depth g c b) :=
  high_min (high_min (high_lo _ _ h) (high_hi _ _ h)) (high_min
    (high_sub high_same (high_abs h.snd.snd)) (high_sub h.fst high_same))

theorem high_score (h : High T (a - b)) (w : Low T g.w) :
    High 0 (score g c a - score g c b) :=
  high_min high_same (high_max high_same (high_sub (high_pay (high_depth _ _ h) w) high_same))

theorem high_eye (P) (h : High T (a-b))
    (n : 0 ≤ T) (e : Low T g.ep) (f : Low T g.flare) :
    High 0 (eye g c P a - eye g c P b) := by
  unfold eye
  split <;> [skip; exact high_same]
  refine high_max high_same (high_min high_same (high_min (high_min ?_ ?_) (high_min ?_ ?_)))
  · exact high_sub high_same (high_times (Price.ofNat 2)
      (high_pay (high_abs (high_lo _ _ h)) f))
  · exact high_sub (high_pay h.snd.snd e) high_same
  · exact high_times (Price.ofNat 1000) (high_sub high_same (h.snd.snd.mono n))
  · exact high_times (Price.ofNat 2) (high_sub (h.fst.mono n) high_same)

end

/-! ## Rendering -/

attribute [local zread] decimal_read sqrt_read

structure Link (g : Gauge K) (r : Hy (Gauge ℝ)) : Prop where
  p : Reads g.p r.p
  ep : Reads g.ep r.ep
  s : Reads g.s r.s
  w : Reads g.w r.w
  flare : Reads g.flare r.flare

namespace Link
variable {g q} {r : Hy (Gauge ℝ)} {Q : Hy (Readout ℝ)}
variable (h : Link g r)
include h

theorem lo_read (a : Reads q Q) :
    Reads (lo g c q) (lo r c Q) :=
  a.snd.fst.sub (low_read _ h.p)

theorem hi_read (a : Reads q Q) :
    Reads (hi g c q) (hi r c Q) :=
  (high_read _ h.p).sub a.snd.fst

theorem depth_read (a : Reads q Q) :
    Reads (depth g c q) (depth r c Q) := by
  unfold depth
  zread [h.lo_read c a, h.hi_read c a, a]

variable (f : Fine g)
include f

theorem score_read (a : Reads q Q) : Reads (score g c q) (score r c Q) := by
  unfold score
  zread [h.depth_read c a, h.w]
  exact f.w.ne'

theorem eye_read (P) (a : Reads q Q) : Reads (eye g c P q) (eye r c P Q) := by
  by_cases e : c = .minus ∧ P = .wide
  · simp only [eye, ite_eq_left e]
    zread [h.lo_read c a, a, h.flare, h.ep] <;> first | exact f.flare.ne' | exact f.ep.ne'
  · simp only [eye, ite_eq_right e]
    exact .zero

theorem clamp_read {x} {X : Hy ℝ} (a : Reads x X) : Reads (clamp g x) (clamp r X) := by
  unfold clamp
  zread [a, h.p, h.s]
  exact f.s.ne'

omit h f in
theorem sight_read {x : Pt K} {X : Hy (Pt ℝ)} (a : Reads x X) : Reads (sight x) (sight X) := by
  simp only [sight]
  zread [a]
  · exact (lt_of_lt_of_le one_pos (le_max_left ..)).ne'
  · intro i
    cases i using Fin.cases
    · exact Reads.zero
    · rename_i i
      simpa using a i.succ

theorem needle_read {x} {X : Hy (Pt ℝ)} {d} {D : Hy (Pt ℝ → ℝ)} (a : Reads x X) (b : Models d D) :
    Reads (needle g x d) (needle r X D) := by
  intro i
  have v : Reads (Pi.single i 1 : Pt K) (Pi.single i 1) := by
    intro j
    by_cases e : j = i
    · subst j
      simpa only [Pi.single_eq_same] using (Reads.one (A := K))
    · simpa only [Pi.single_eq_of_ne e] using (Reads.zero (A := K))
  have u := b (mem_univ _) v
  have s := b (mem_univ _) (sight_read a)
  exact u.div (h.clamp_read f s) (f.clamp_ne _)

variable [TransferTheory] [FilterTheory]

theorem sleeve
    {a : Pt K → Readout K} {b : Hy (Pt ℝ → Readout ℝ)}
    {σ : K} {τ : Hy ℝ} {u : ℝ}
    (t : Reads σ τ) (v : ExactPrice u σ) (p : 0 < u)
    (m : Models a b) (e : ∀ x, Hol a (disc u x)) :
    (ink g c a).Link (raw r c b τ) := by
  refine ⟨?_, ?_, fun P => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun _ _ hx _ hx' => h.score_read c f (m hx hx')
  · exact fun _ hx _ hx' => h.score_read c f (m hx hx')
  · exact fun _ hx _ hx' => h.lo_read c (m hx hx')
  · exact fun _ _ _ _ => h.w
  · exact fun _ hx _ hx' => h.eye_read c f P (m hx hx')
  · intro x _ _ hx'
    let z := fun y => lo g c (a y)
    have mh : ModelsOn z (fun y => lo r c (b y)) (disc u x) :=
      fun _ _ _ hy => h.lo_read c (m trivial hy)
    have eh : Hol z (disc u x) :=
      fun _ A B => (e x A B).snd.fst.sub (.const _)
    exact h.needle_read f hx' (fun _ _ _ w => mh.render_difZ eh t v p le_rfl hx' w)

end Link

/-! ## Joint lifting -/

structure Wash (j : K → Sleeve K) : Prop where
  val (w) : Lifts (fun x : K × Pt K => (j x.1).val w x.2)
  eye (P) : Lifts (fun x : K × Pt K => ((j x.1).panel P).eye x.2)
  depth (P) : Lifts (fun x : K × Pt K => ((j x.1).panel P).depth x.2)
  retreat (P) : Lifts (fun x : K × Pt K => ((j x.1).panel P).retreat x.2)
  normal (P) : Lifts (fun x : K × Pt K => ((j x.1).panel P).normal x.2)

theorem washed {j : K → Sleeve K} {r : Hy (ℝ → Sleeve ℝ)}
    (m : ∀ {x} {X : Hy ℝ}, Reads x X → (j x).Link (r X)) : Wash j where
  val w := ⟨fun x => (r x.1).val w x.2,
    fun _ _ _ hx => (m hx.fst).val w trivial hx.snd⟩
  eye P := ⟨fun x => ((r x.1).panel P).eye x.2,
    fun _ _ _ hx => ((m hx.fst).panel P).eye trivial hx.snd⟩
  depth P := ⟨fun x => ((r x.1).panel P).depth x.2,
    fun _ _ _ hx => ((m hx.fst).panel P).depth trivial hx.snd⟩
  retreat P := ⟨fun x => ((r x.1).panel P).retreat x.2,
    fun _ _ _ hx => ((m hx.fst).panel P).retreat trivial hx.snd⟩
  normal P := ⟨fun x => ((r x.1).panel P).normal x.2,
    fun _ _ _ hx => ((m hx.fst).panel P).normal trivial hx.snd⟩

theorem Link.wash [TransferTheory] [FilterTheory]
    {g : Gauge K} {r : Hy (Gauge ℝ)}
    (h : Link g r) (f : Fine g) {a : K → Pt K → Readout K}
    {u : ℝ} (p : 0 < u)
    (m : Lifts (Function.uncurry a)) (e : ∀ v x, Hol (a v) (disc u x)) :
    Wash (fun v => ink g c (a v)) := by
  obtain ⟨b, m⟩ := m
  apply washed (r := fun v => raw r c (fun x => b (v, x)) (stepR u))
  intro v V hv
  refine h.sleeve c f (.mon u) (.mon u) p ?_ (e v)
  exact fun _ _ _ hx => m trivial (hv.pair hx)

/-! ## Symmetry of normals -/

/-- If readouts are identical through a time translation, so are normals. -/
theorem normal_eq {a b : Pt K → Readout K} (P) (t : Pt K → Pt K)
    (h : ∀ x y, t (x+y) = t x + y)
    (s : ∀ x (i : Fin 3), t x i.succ = x i.succ)
    (e : ∀ x, b (t x) = a x) (x : Pt K) :
    ((ink g c b).panel P).normal (t x) = ((ink g c a).panel P).normal x := by
  have r : sight (t x) = sight x := by simp only [sight, s]
  have d (v) :
      difZ (fun y => lo g c (b y)) (t x) v =
      difZ (fun y => lo g c (a y)) x v := by
    have u : HasDifZ (fun y => lo g c (b y)) (t x) v =
        HasDifZ (fun y => lo g c (a y)) x v := by
      funext
      simp only [HasDifZ, ← h, e]
    unfold difZ
    rw [u]
    simp only [e]
  funext i
  simp only [ink, write, needle, d, r]

end Paint

open Silo Stage Filter
open ZoomCalc.Cart (size)
open Room (Pin)
open Hall (spatialPart)

local notation "p" => K.real Grain.p
local notation "ep" => K.real Grain.ep

/-! ## Fees for sleeve rendering and motions

We calibrate the sleeve's small scales straight from the calendar,
with a single unit `spot` for rendering derivatives etc.
-/

namespace Cup

variable [Request] [Design] [Forecast] [Block] [Grain]

def gaugeOf {A : Type} [Field A] (P E : A) (h : Hall A) (y : Almanac A) :
    Paint.Gauge A where
  «p» := P
  «ep» := E
  s := h.s
  w := y.width.wide
  flare := h.d ^ s 251

def gaugeRaw (r : Print) : Paint.Gauge ℝ :=
  gaugeOf Grain.p Grain.ep r.hall r.year

/-- Rendering scale. -/
def spot (r : Print) : ℝ :=
  r.year.X⁻¹ ^ c 99

variable [Zoom]

def gauge (b : Brochure) : Paint.Gauge K :=
  gaugeOf p ep b.hall b.slip.toAlmanac

abbrev cost (b : Brochure) : ℝ := b.slip.x * c 99

section
omit [Request] [Design] [Forecast] [Block]

theorem p_pos : 0 < p := by simpa using K.real_strictMono Grain.pos

theorem ep_pos : 0 < ep := by simpa using K.real_strictMono Grain.ep_pos

theorem p_tiny : p ≤ 1/10^120 := by
  simpa only [map_div₀, map_one, map_pow, map_ofNat] using K.real_strictMono.monotone Grain.tiny

theorem p_low : Low 0 p := (ExactPrice.real Grain.pos.ne').low

theorem ep_low : Low 0 ep := (ExactPrice.real Grain.ep_pos.ne').low

end

/-- Basic scales for a wall sleeve. -/
structure Firing (D : ℝ) (b : Brochure) : Prop
    extends b.slip.Tailored, b.slip.Patterns D where
  gauge_reads : Paint.Link (gauge b) (gaugeRaw b.print)
  reads : Reads (mon (cost b)) (spot b.print)
  coins : b.hall.Coins D
  small : b.hall.d ≤ p

/-- Fees for actual stages. Read our rendering scale from the
stage's own `X`; in addition we get the width stamps they use,
which is important for the various motion prices below. -/
theorem firing [Aperture] [Vista] [Bell] [Rider] [Forecast.Ready]
    [AlmanacTables] [Desk] [Calendar]
    {P : Province} (hp : P.OK) (small : P.hall.d ≤ p) {x : Stagebill} (hx : x.OK P) :
    Firing Calendar.dw x.b := by
  have := hp.compact
  have run : Calendar.Run x.i := Calendar.today.mono (by rcases hx.index with h|h <;> omega)
  have t : x.b.slip.Tailored := hx.edition.slip ▸ Calendar.tailored hp.main run
  have d := hx.edition.date
  have l := hx.edition.link
  refine {
    toTailored := t
    toPatterns := hx.edition.slip ▸ Calendar.patterns hp.main run
    gauge_reads := ⟨Reads.real _, Reads.real _, l.s, d.width.wide, l.d.pow _⟩
    reads := ?_
    coins := hx.hall ▸ hp.conditions.coins
    small := hx.hall ▸ small
  }
  have w : Reads (mon (-x.b.slip.x)) x.b.print.year.X := t.X ▸ d.X
  have u := w.inv (mon_pos _).ne'
  rw [mon_neg, inv_inv] at u
  have pow (n : ℕ) : mon (x.b.slip.x * n) = mon x.b.slip.x ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, mon_add, ih, pow_succ]
  rw [cost, pow]
  exact u.pow _

namespace Firing
variable {D : ℝ} {b : Brochure} (h : Firing D b)
include h

theorem scale : 0 ≤ D := by
  rcases h.d_cases with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem wide : Calendar.Stamp b.slip.fee.wide b.slip.width.wide :=
  h.stamps.wide

theorem flare : Calendar.Stamp (D * s 251) (gauge b).flare :=
  h.coins.d.pow _

theorem spin : Calendar.Stamp (D * T.sVal) b.hall.s :=
  h.coins.s

theorem fine : Paint.Fine (gauge b) where
  pos := p_pos
  tiny := p_tiny.trans (by karith)
  «ep» := ep_pos
  s := h.spin.pos
  w := h.wide.pos
  thick := by
    have k := (h.wide.price.high h.toTailored.wide_pos).abs_lt
      (show Low 0 (p^2) by simpa using p_low.pow 2)
    rw [abs_of_nonneg (pow_nonneg p_pos.le _)] at k
    exact (le_abs_self _).trans k.le
  flare := h.flare.pos
  small := by
    have i : 2 ≤ s 251 := by
      exact_mod_cast (show 2 ≤ (s 251 : ℝ) by eprice [])
    exact (pow_le_pow_left₀ h.coins.d.pos.le h.small _).trans
      (pow_le_pow_of_le_one p_pos.le (p_tiny.trans (by karith)) i)

omit h [Grain] [Block] in
theorem cost_pos (b) : 0 < cost b := by eprice [b.slip.pos]

theorem old_le : b.slip.old ≤ b.slip.x := by
  rw [h.rate]
  eprice [h.old_pos]

theorem spin_le : D * T.sVal ≤ b.slip.old := by
  have m := (lt_div_iff₀ (by eprice [])).mp h.x_base
  rw [h.rate] at m
  have n := h.page
  have k : (b.slip.oldPage.ratio : ℝ) ≤ b.slip.page.v 245 := by
    refine (Nat.cast_le.mpr (n.le _)).trans ?_
    eprice []
  refine le_trans (mul_le_mul_of_nonneg_left (show T.sVal ≤ (s 790 : ℝ) by eprice []) h.scale) ?_
  apply le_of_mul_le_mul_right ?_ (show (0:ℝ) < b.slip.page.v 245 by eprice [])
  exact m.le.trans (mul_le_mul_of_nonneg_left k h.old_pos.le)

theorem nominal : b.slip.x * c 95 + D * T.sVal ≤ cost b := by
  refine (add_le_add le_rfl (h.spin_le.trans h.old_le)).trans ?_
  eprice [b.slip.pos]

theorem fee_le : b.slip.fee.wide ≤ b.slip.old := by
  eprice [h.old_pos, h.wide_narrow, h.narrow_deep, h.deep_finer, h.finer_old]

theorem spend : b.slip.fee.wide + D * T.sVal < b.slip.old * c 75 := by
  refine (add_le_add h.fee_le h.spin_le).trans_lt ?_
  eprice [h.old_pos]

theorem coupon : b.slip.fee.wide < b.slip.x * b.slip.page.v 216 := by
  eprice [h.fee_le.trans h.old_le, b.slip.pos]

theorem awl : b.slip.old * c 75 ≤ Wallet.awl b := by
  unfold Wallet.awl
  split
  · exact mul_le_mul_of_nonneg_right h.old_le (by eprice [])
  · exact mul_le_mul_of_nonneg_left (by eprice []) h.old_pos.le

theorem jacket {x y} (d : Wallet.jacket b .wall x y) :
    Price (b.slip.old * c 75) (y-x) := by
  rcases d with d | ⟨e, d, -⟩
  · exact d.mono (mul_le_mul h.old_le (by eprice []) (by eprice []) b.slip.pos.le)
  · exact (Price.pair (a := y.1-x.1) (by rw [e, sub_self]; exact .zero) d).mono h.awl

theorem wide_small : b.slip.width.wide ≤ b.hall.d ^ s 272 / 1000 := by
  have f : D * s 272 < b.slip.fee.wide :=
    h.past_lb.trans (by linarith only [h.past_wide, h.past_pos])
  have k := h.coins.d.pow (s 272)
  have t : High (D * s 272) (b.slip.width.wide * 1000) := by
    simpa only [add_zero] using (h.wide.price.high f).mul_price (Price.ofNat 1000)
  apply (le_div_iff₀ (by karith)).mpr
  exact (le_abs_self _).trans ((t.abs_lt k.low).le.trans (abs_of_pos k.pos).le)

theorem wide_le : b.slip.width.wide ≤ b.hall.d ^ s 272 :=
  h.wide_small.trans (div_le_self (pow_nonneg h.coins.d.pos.le _) (by karith))

end Firing
end Cup

/-! ## Physical fees

In physical coordinates we pay both Cartesian and radius fees.
To call on course estimates we often want to translate back to a
state. For instance, near a pose we can estimate change of angle
reading, hence score variation on its rendering.
-/

namespace Cup
open Room.Zones (Frame stride)

variable [Zoom]

/-- Wallet motion, spending Cartesian price on the radius fee. -/
theorem afford [AxK.Theory] {P T q : ℝ} {s : K} {x y : Pin}
    (budget : T + q < P) (q0 : 0 ≤ q) (low : Low q s)
    (d : Price P (y - x)) :
    Frame.pace ⟨s, T⟩ x y :=
  ⟨d.high ((le_add_of_nonneg_right q0).trans_lt budget),
    ((AxK.price_srad_sub d.snd).div low).high (lt_sub_iff_add_lt.mpr budget)⟩

theorem stride_R (h : Hall K) (x y : Pin) :
    stride h.s x y = h.R y.2 - h.R x.2 := by
  unfold Hall.R
  rw [← sub_div, sub_sub_sub_cancel_right]
  rfl

end Cup

/-! ## Contract -/

section Contract
variable [Request] [Design] [Forecast] [Block] [Factory] [Grain] [AddressBook]

namespace Cup

/-- Mouth of the wall, safely inside the chart. -/
def mouth [Zoom] (z : Param K) : Prop :=
  z.1 1 ∈ Icc (0.12*p) (1.08*p) ∧ |z.2| ≤ 1.152

/-- A bit further inside, still including the aperture of interest. -/
def bite [Zoom] (z : Param K) : Prop :=
  z.1 1 ∈ Icc (0.18*p) (1.06*p) ∧ |z.2| ≤ 1.15

/-- Summing the seals of the two halves;
nonzero readings will be from exactly one of them. -/
def sum [Zoom] (s : K) (c : Bool → Course K) (x : Pt K) : Paint.Readout K :=
  let f e := AddressBook.print.seal p s e (c e) x
  f false + f true

def sumRaw (τ s : ℝ) (c : Bool → Course ℝ) (x : Pt ℝ) : Paint.Readout ℝ :=
  let f e := AddressBook.print.sealRaw τ Grain.p s e (c e) x
  f false + f true

section
variable [Zoom] (b : Brochure) (w : Copy)

/-- Agreement at `x` as read in *physical* coordinates. Used inside
sheet; the pose is through the actual course including flip. -/
def pose (e : Bool) (z : Param K) (x : Pin) : Prop :=
  Factory.studio.place b w e x.1 z = x.2

def read (x : Pin) :=
  sum b.hall.s (fun e => Factory.studio.chart b w e x.1) x.2

def angle (x : Pin) : K := (read b w x).2.1
def lo (x : Pin) : K := angle b w x - low p w
def hi (x : Pin) : K := high p w - angle b w x

/-- Score readout for aperture tests. Compare `Paint.score`. -/
def symbol (d : K) : K :=
  min 30 (max (-70) (d / b.slip.width.wide - 50))

end
end Cup

/-! ## Builders

The staging contract attaches both cores and sleeves to the wall
layer; this makes one piece of the assembly. We also deliver
the trench service, specified here by explicit wiring only;
its geometric properties come from `Address`.
-/

namespace Envelope
open Cup

def gaugeK [Zoom] (r : Hy Print) : Paint.Gauge K where
  «p» := p
  «ep» := ep
  s := K.of (gaugeRaw r).s
  w := K.of (gaugeRaw r).w
  flare := K.of (gaugeRaw r).flare

omit [Factory] [AddressBook] in
theorem gaugeK_eq [Zoom] {b : Brochure}
    (hr : Paint.Link (gauge b) (gaugeRaw b.print)) :
    gaugeK b.print = gauge b := by
  dsimp only [gaugeK]
  rw [hr.s.of_eq, hr.w.of_eq, hr.flare.of_eq]
  rfl

def addon : Addon where
  raw r l w :=
    let chart := Factory.studio.chartRaw r l w
    Paint.raw (gaugeRaw r) w (sumRaw (spot r) r.hall.s chart) (spot r)
  zoom r l w :=
    let chart := Factory.studio.chartK r l w
    let g := gaugeK r
    Paint.ink g w (Cup.sum g.s chart)

@[instance_reducible]
def performance : Show := ⟨Factory.studio.piece addon⟩

@[instance_reducible]
def trench : Pole.Intake where
  raw r l e := AddressBook.print.cableRaw (spot r) Grain.p
    (fun w => Factory.studio.chartRaw r l w e)
  zoom r l e := AddressBook.print.cable p
    (fun w => Factory.studio.chartK r l w e)

end Envelope

/-- Claiming these builders. -/
class Tradition [Show] [Pole.Intake] : Prop where
  piece : Show.piece = Factory.studio.piece Envelope.addon
  raw : Pole.Intake.raw = Envelope.trench.raw
  zoom [Zoom] : Pole.Intake.zoom = Envelope.trench.zoom

theorem Envelope.tradition : letI := performance; letI := trench; Tradition := by
  let := performance; let := trench
  exact ⟨rfl, rfl, rfl⟩

section
variable [PiecerAll] [Show] [Pole.Intake] [Fit] [Tradition]

theorem Tradition.cast : Factory.studio.cast :=
  ⟨_, Fit.eq.trans Tradition.piece⟩

theorem Envelope.casting : Casting := ⟨Tradition.cast⟩

end

variable [PiecerAll]

namespace Cup

section
variable [Zoom] (b : Brochure) (w : Copy)

/-- Accessors for actual sleeves in the assembly. -/
def silk (v : K) : Sleeve K := Wallet.silk .wall b w.slot v
def val (W : Bool) (x : Pin) := (silk b w x.1).val W x.2
def apron (x : Pin) := (silk b w x.1).apron x.2
def panel (P : Panel) (v : K) := (silk b w v).panel P
def eye (P : Panel) (x : Pin) := (panel b w P x.1).eye x.2

abbrev pace (h : Hall K) (T : ℝ) := Room.Zones.Frame.pace ⟨h.s, T⟩

/-- Nomination analytic at this expense through launch prefixes. -/
def paid (T : ℝ) (e : Bool) (v : K) (z : Param K) : Prop :=
  ∀ y ∈ route w z,
    Hol (Function.uncurry b.nom) (disc T (v, Factory.studio.place b w e v y))

/-- Correct readings of one cup.

The `pace` board estimates changes even under a tight budget,
without requiring the nomination to be paid there. For analyticity
at a given price, though, one does need to have paid through prefixes.
-/
structure Hot : Prop where
  fine : Paint.Fine (gauge b)
  decoded {x} : 0.1 ≤ (read b w x).1 →
    ∃ e z, pose b w e z x ∧ (read b w x).2 = (z.1 1, z.2)
  full {e z x} : z ∈ Address.inset p → pose b w e z x →
    read b w x = (1, z.1 1, z.2)
  width (x) : Hol (read b w) (disc (cost b) x)
  lifts : Lifts (read b w)
  wet {e z x T} : mouth z → pose b w e z x → 0 ≤ T →
    paid b w T e x.1 z → Hol (read b w) {y | pace b.hall T x y}
  step {e z x T y} : bite z → pose b w e z x → 0 ≤ T → pace b.hall T x y →
    ∃ z', mouth z' ∧ pose b w e z' y ∧ High T (z'-z)
  echo {v v' t} : Wallet.Tick b v v' t → ∀ x,
    read b w (v', AxK.shiftT t x) = read b w (v, x)
  rot : Wallet.Still b → ∀ v a x, read b w (v, AxK.rot a x) = read b w (v, x)
  rev : Wallet.Still b → ∀ v x, read b w (v, AxK.rev x) = read b w (v, x)
  ink : silk b w =
    fun v => Paint.ink (gauge b) w (fun x => read b w (v, x))
  wash : Paint.Wash (silk b w)
  link {v} {l : Hy (Ledger ℝ)} : (b.ledger v).Link l →
    (silk b w v).Link ((Piecer.piece .wall).sleeveRaw b.print l w.slot)

/-- Across cups, even advancing the clock and changing the viewer. -/
structure Slide (b b' : Brochure) (w : Copy) : Prop where
  step {e z x y δ} : bite z → pose b w e z x → δ ≤ p^30 →
    size (spatialPart (y.2 - x.2)) ≤ δ → |b.hall.R y.2 - b.hall.R x.2| ≤ δ →
    ∃ z', mouth z' ∧ pose b' w e z' y ∧
      size (z' - later (unflip e (y.2 0 - x.2 0)) z) ≤ δ / p^10 + b.hall.d ^ s 628

abbrev period (g : Ensemble) := g.y.b.slip.x * g.y.b.slip.page.v 216

/-- In a single ensemble, the closer tracking price. -/
structure Drift (g : Ensemble) (w : Copy) : Prop where
  step (d d') {e z x} : bite z → pose (g.day d).b w e z x →
    ∃ z', mouth z' ∧ pose (g.day d').b w e z' x ∧ Price (period g) (z'-z)

end
end Cup

section
variable [Aperture] [Vista] [Bell] [Rider]

/-- Wall contract through a province. -/
structure Tea [AlmanacTables] [Zoom] [Desk] [Calendar] (P : Province) : Prop where
  lease : Lease Factory.studio P
  firing {x : Stagebill} : x.OK P → Cup.Firing Calendar.dw x.b
  hot {x : Stagebill} : x.OK P → ∀ w, Cup.Hot x.b w
  slide {x y : Stagebill} : x.OK P → y.OK P → ∀ w, Cup.Slide x.b y.b w
  drift {g : Ensemble} : g.OK P → ∀ w, Cup.Drift g w

/-- Wall staging, readouts and explicit trench data through the assembly. -/
class Teapot [Pole.Intake] : Prop where
  cast : Factory.studio.cast
  raw (r l e) : Pole.Intake.raw r l e =
    AddressBook.print.cableRaw (Cup.spot r) Grain.p
      (fun w => Factory.studio.chartRaw r l w e)
  intake [Zoom] (b : Brochure) (v e) : Pole.Intake.zoom b.print (b.ledger v) e =
    AddressBook.print.cable p (fun w => Factory.studio.chart b w e v)
  tea [AlmanacTables] [Zoom] [Desk] [Calendar] {P : Province} : P.OK → Tea P

end

end Contract

/-! ## Mouth safety -/

namespace Cup
variable [Zoom]

theorem coord_le [GenericAPI.SizeTheory] (z : Param K) :
    |z.1 1| ≤ size z ∧ |z.2| ≤ size z :=
  let i : Cart.Index (Param K) := Sum.inl ⟨1, ()⟩
  let j : Cart.Index (Param K) := Sum.inr ()
  ⟨Cart.abs_coord_le_size z i, Cart.abs_coord_le_size z j⟩

theorem later_coord (t) (z : Param K) :
    (later t z).1 1 = z.1 1 ∧ (later t z).2 = z.2 := by simp [later, axis]

theorem later_coord_le [GenericAPI.SizeTheory] {t δ} {z z' : Param K}
    (h : size (z' - later t z) ≤ δ) :
    |z'.1 1 - z.1 1| ≤ δ ∧ |z'.2 - z.2| ≤ δ := by
  rw [← (later_coord t z).1, ← (later_coord t z).2]
  exact ⟨(coord_le _).1.trans h, (coord_le _).2.trans h⟩

theorem pace_near [AxK.Theory] {h : Hall K} {x : Room.Pin} (hs : 0 < h.s) (T : ℝ) :
    ∀ᶠ y in nhdsZ x, pace h T x y := by
  obtain ⟨q, l⟩ := exists_low hs.ne'
  exact (eventually_high_nhdsZ (T + max q 0 + 1)).mono fun _ d =>
    afford (lt_add_one _) (le_max_right _ _) (l.mono (le_max_left _ _)) d.price

variable [Grain] {z z' : Param K}

theorem p_thin : p^2 ≤ 0.0001*p := by
  karith [mul_le_mul_of_nonneg_right (show p ≤ 0.0001 by karith [p_tiny]) p_pos.le]

theorem high_thin {x : K} (h : High 0 x) : |x| ≤ p^2 := by
  apply le_trans (h.abs_lt (show Low 0 (p^2) by simpa using p_low.pow 2)).le
  exact (abs_of_nonneg (sq_nonneg _)).le

theorem bite_of {z : Param K} (a : z.1 1 ∈ Icc (0.2*p) (1.05*p)) (t : |z.2| ≤ 1.15) :
    bite z :=
  ⟨⟨by karith [a.1, p_pos], by karith [a.2, p_pos]⟩, t⟩

theorem bite.shift (h : bite z) (a : |z'.1 1-z.1 1| ≤ p^2) (t : |z'.2-z.2| ≤ p^2) :
    mouth z' := by
  obtain ⟨lo, hi⟩ := abs_le.mp a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · karith [h.1.1, lo, p_thin, p_pos]
  · karith [h.1.2, hi, p_thin, p_pos]
  · karith [abs_sub_abs_le_abs_sub z'.2 z.2, t, h.2, p_thin, p_tiny]

theorem bite.high (h : bite z) (d : High 0 (z'-z)) : mouth z' :=
  h.shift (high_thin (d.fst.apply 1)) (high_thin d.snd)

theorem bite.mouth (h : bite z) : mouth z :=
  h.high (by rw [sub_self]; exact .zero)

theorem mouth.high (h : mouth z) (d : High 0 (z'-z)) : z' ∈ Address.inset p := by
  have a : |z'.1 1-z.1 1| ≤ p^2 := high_thin (d.fst.apply 1)
  have t : |z'.2-z.2| ≤ p^2 := high_thin d.snd
  obtain ⟨lo, hi⟩ := abs_le.mp a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · karith [h.1.1, lo, p_thin, p_pos]
  · karith [h.1.2, hi, p_thin, p_pos]
  · karith [abs_sub_abs_le_abs_sub z'.2 z.2, t, h.2, p_thin, p_tiny]

theorem mouth.inset (h : mouth z) : z ∈ Address.inset p :=
  h.high (by rw [sub_self]; exact .zero)

theorem mouth.sheet (h : mouth z) : z ∈ Course.sheet p :=
  ⟨⟨by karith [h.1.1, p_pos], by karith [h.1.2, p_pos]⟩, by karith [h.2]⟩

end Cup

variable [Request] [Design] [Forecast] [Block] [Factory] [Grain] [AddressBook]
variable [PiecerAll]

/-! ## Valuation -/

section Markings
variable [Zoom]

namespace Cup.Hot
variable {b : Brochure} {w : Copy} {x y : Pin} {W e : Bool} {P : Panel} {z : Param K}
variable (h : Hot b w)
include h

theorem val_eq (W x) : val b w W x = Paint.score (gauge b) w (read b w x) := by
  rw [val, h.ink]; rfl

theorem eye_eq (P x) : eye b w P x = Paint.eye (gauge b) w P (read b w x) := by
  rw [eye, panel, h.ink]; rfl

theorem apron_eq (W) : apron b w = val b w W := by
  funext x; rw [apron, val, h.ink]; rfl

theorem val_mem (W x) : val b w W x ∈ Icc (-70) 30 := by
  rw [h.val_eq]; exact Paint.score_mem ..

theorem awake (s : -70 < val b w W x) :
    ∃ e z, bite z ∧ pose b w e z x := by
  rw [h.val_eq] at s
  obtain ⟨a, t, m⟩ := h.fine.awake s
  obtain ⟨e, z, q, g⟩ := h.decoded m
  rw [g] at a t
  exact ⟨e, z, bite_of a t, q⟩

theorem bright (bright : 0 < eye b w P x) :
    w = .minus ∧ P = .wide ∧ |lo b w x| ≤ b.hall.d ^ s 251 ∧
    ∃ e z, bite z ∧ pose b w e z x ∧ z.2 ∈ Icc ep 1.135 := by
  rw [h.eye_eq] at bright
  obtain ⟨c, j, a, t, d, m⟩ := h.fine.bright bright
  obtain ⟨e, z, q, g⟩ := h.decoded m
  rw [g] at a t
  refine ⟨c, j, d, e, z, bite_of a ?_, q, t⟩
  rw [abs_of_nonneg (lt_of_lt_of_le h.fine.ep t.1).le]
  exact le_trans t.2 (by karith)

section
variable (m : mouth z) (q : pose b w e z x)
include m q

theorem reading : read b w x = (1, z.1 1, z.2) :=
  h.full m.inset q

theorem angle_eq : angle b w x = z.1 1 := by rw [angle, h.reading m q]

theorem time_eq : (read b w x).2.2 = z.2 := by rw [h.reading m q]

theorem mark_eq : (read b w x).1 = 1 := by rw [h.reading m q]

theorem valuation (W) :
    val b w W x = symbol b (min (min (lo b w x) (hi b w x)) (1.14 - |z.2|)) := by
  rw [h.val_eq, Paint.score, h.fine.full w (h.mark_eq m q), h.time_eq m q]
  rfl

theorem sides (t : |z.2| ≤ 1.137) (W) :
    val b w W x = symbol b (min (lo b w x) (hi b w x)) := by
  rw [h.val_eq, Paint.score, h.fine.sides w (h.mark_eq m q) (by rwa [h.time_eq m q])]
  rfl

theorem val_lo (t : |z.2| ≤ 1.137) (a : z.1 1 ≤ 0.5*p) (W) :
    val b w W x = symbol b (lo b w x) := by
  rw [← h.angle_eq m q] at a
  rw [h.val_eq, Paint.score, h.fine.side_lo (h.mark_eq m q) (by rwa [h.time_eq m q]) a]
  rfl

theorem val_hi (t : |z.2| ≤ 1.137) (a : 0.7*p ≤ z.1 1) (W) :
    val b w W x = symbol b (hi b w x) := by
  rw [← h.angle_eq m q] at a
  rw [h.val_eq, Paint.score, h.fine.side_hi (h.mark_eq m q) (by rwa [h.time_eq m q]) a]
  rfl

end

theorem angle_lifts : Lifts (angle b w) := by
  obtain ⟨f, k⟩ := h.lifts
  exact ⟨fun x => (f x).2.1, fun _ _ _ hx => (k trivial hx).snd.fst⟩

theorem lo_lifts : Lifts (lo b w) := by
  obtain ⟨f, k⟩ := h.angle_lifts
  exact ⟨fun x => f x - rep (low p w), fun _ _ _ hx => (k trivial hx).sub (.rep _)⟩

theorem hi_lifts : Lifts (hi b w) := by
  obtain ⟨f, k⟩ := h.angle_lifts
  exact ⟨fun x => rep (high p w) - f x, fun _ _ _ hx => (Reads.rep _).sub (k trivial hx)⟩

theorem angle_width (x) : Hol (angle b w) (disc (cost b) x) :=
  fun _ a g => (h.width _ a g).snd.fst

theorem lo_width (x) : Hol (lo b w) (disc (cost b) x) :=
  fun _ a g => (h.angle_width _ a g).sub (.const _)

theorem hi_width (x) : Hol (hi b w) (disc (cost b) x) :=
  fun _ a g => (Arc.const _).sub (h.angle_width _ a g)

theorem germ (m : mouth z) (e v) :
    (fun z' => angle b w (v, Factory.studio.place b w e v z')) =ᶠ[nhdsZ z] fun z' => z'.1 1 :=
  (eventually_high_nhdsZ 0).mono fun z' d =>
    congrArg (fun x => x.2.1) (h.full (e := e)
      (x := (v, Factory.studio.place b w e v z')) (m.high d) rfl)

section
variable {T : ℝ}
variable (m : bite z) (q : pose b w e z x) (n : 0 ≤ T) (d : pace b.hall T x y)
include m q n d

theorem high_read : High T (read b w y - read b w x) := by
  obtain ⟨_, m', q', a⟩ := h.step m q n d
  rw [h.reading m' q', h.reading m.mouth q]
  exact High.pair Paint.high_same ((a.fst.apply 1).pair a.snd)

theorem high_angle : High T (angle b w y - angle b w x) :=
  (h.high_read m q n d).snd.fst

theorem high_lo : High T (lo b w y - lo b w x) :=
  Paint.high_lo (gauge b) w (h.high_read m q n d)

theorem high_hi : High T (hi b w y - hi b w x) :=
  Paint.high_hi (gauge b) w (h.high_read m q n d)

theorem high_val (wage : Low T b.slip.width.wide) (W) :
    High 0 (val b w W y - val b w W x) := by
  rw [h.val_eq, h.val_eq]
  exact Paint.high_score _ _ (h.high_read m q n d) wage

theorem high_eye (flare : Low T (b.hall.d ^ s 251)) (P) :
    High 0 (eye b w P y - eye b w P x) := by
  rw [h.eye_eq, h.eye_eq]
  exact Paint.high_eye _ _ P (h.high_read m q n d) n (ep_low.mono n) flare

theorem nearby (t : |z.2| ≤ 1.136) (W) :
    val b w W y = symbol b (min (lo b w y) (hi b w y)) ∧
    (z.1 1 ≤ 0.49*p → val b w W y = symbol b (lo b w y)) ∧
    (0.71*p ≤ z.1 1 → val b w W y = symbol b (hi b w y)) := by
  obtain ⟨z', m', q', a⟩ := h.step m q n d
  have u : |z'.2-z.2| ≤ p^2 := high_thin (a.mono n).snd
  have k : |z'.1 1-z.1 1| ≤ p^2 := high_thin ((a.mono n).fst.apply 1)
  have t' : |z'.2| ≤ 1.137 := by
    karith [abs_sub_abs_le_abs_sub z'.2 z.2, u, p_thin, p_tiny, t]
  refine ⟨h.sides m' q' t' W, fun v => h.val_lo m' q' t' ?_ W,
    fun v => h.val_hi m' q' t' ?_ W⟩
  · karith [v, (abs_le.mp k).2, p_thin, p_pos]
  · karith [v, (abs_le.mp k).1, p_thin, p_pos]

end

variable [AxK.Theory] (m : bite z) (q : pose b w e z x) (t : |z.2| ≤ 1.136)
include m q t

theorem lo_germ (a : z.1 1 ≤ 0.49*p) (W) :
    val b w W =ᶠ[nhdsZ x] fun y => symbol b (lo b w y) :=
  (pace_near h.fine.s 0).mono fun _ d => (h.nearby m q le_rfl d t W).2.1 a

theorem hi_germ (a : 0.71*p ≤ z.1 1) (W) :
    val b w W =ᶠ[nhdsZ x] fun y => symbol b (hi b w y) :=
  (pace_near h.fine.s 0).mono fun _ d => (h.nearby m q le_rfl d t W).2.2 a

end Cup.Hot

/-! ## Drift and slide

If a reading is in use at any year in an ensemble we have
a good pose at both years, hence also tight tracking of angle.
Likewise for arbitrary change of clock, viewer or year in the
province, with a looser rate.
-/

namespace Tea
open Cup
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar]
variable {P : Province} (h : Tea P)
variable {w : Copy} {x y : Pin} {e : Bool} {z : Param K}
include h

section
variable {g : Ensemble} (hg : g.OK P) {d : Bool} (d' : Bool)
variable (m : bite z) (q : pose (g.day d).b w e z x)
include hg m q

theorem drift_angle : Price (period g)
    (angle (g.day d').b w x - angle (g.day d).b w x) := by
  obtain ⟨_, m', q', u⟩ := (h.drift hg w).step d d' m q
  rw [(h.hot (hg.day d') w).angle_eq m' q', (h.hot (hg.day d) w).angle_eq m.mouth q]
  exact u.fst.apply 1

theorem drift_ratio : High 0
    ((angle (g.day d').b w x - angle (g.day d).b w x) / g.y.b.slip.width.wide) := by
  simpa only [sub_self] using
    ((h.drift_angle hg d' m q).high (h.firing hg.y).coupon).div (h.firing hg.y).wide.low

end

theorem slide_angle [GenericAPI.SizeTheory] {a a' : Stagebill}
    (ha : a.OK P) (ha' : a'.OK P)
    (m : bite z) (q : pose a.b w e z x)
    {δ} (u : δ ≤ p^30) (s₀ : size (spatialPart (y.2-x.2)) ≤ δ)
    (r : |a.b.hall.R y.2 - a.b.hall.R x.2| ≤ δ) :
    |angle a'.b w y - angle a.b w x| ≤ δ / p^10 + a.b.hall.d ^ s 628 := by
  obtain ⟨_, m', q', k⟩ := (h.slide ha ha' w).step m q u s₀ r
  rw [(h.hot ha' w).angle_eq m' q', (h.hot ha w).angle_eq m.mouth q]
  exact (later_coord_le k).1

end Tea

end Markings

/-! ## Widths and the wallet

The aperture score varies negligibly through the jacket: when
asleep at both points it's constant exactly; otherwise it gives a
pose, through which we can estimate the change directly.
-/

namespace Cup.Hot
variable [Zoom] {b : Brochure} {w : Copy} (h : Hot b w)
include h

section
variable [AxK.Theory] {D : ℝ} (f : Firing D b) {x y : Pin} {W : Bool}
include f

private theorem soft_awake (d : Price (b.slip.old * c 75) (y-x))
    (s : -70 < val b w W x) :
    High 0 (val b w W y - val b w W x) := by
  have m : pace b.hall b.slip.fee.wide x y :=
    afford f.spend (mul_nonneg f.scale (by eprice [])) f.spin.low d
  obtain ⟨_, _, a, q⟩ := h.awake s
  exact h.high_val a q f.toTailored.wide_pos.le m f.wide.low W

theorem soft (d : Price (b.slip.old * c 75) (y-x)) (W) :
    High 0 (val b w W y - val b w W x) := by
  rcases lt_or_eq_of_le (h.val_mem W x).1 with a|a
  · exact h.soft_awake f d a
  rcases lt_or_eq_of_le (h.val_mem W y).1 with b|b
  · exact (h.soft_awake f d.sub_symm b).sub_symm
  · rw [← a, ← b]; exact Paint.high_same

end

theorem visible (P) : Wallet.Visible b (fun v => (silk b w v).panel P) where
  eye v x := by
    change eye b w P (v, x) ∈ _
    rw [h.eye_eq]
    exact Paint.eye_mem ..
  retreat v x := by rw [h.ink]; exact h.fine.w
  lifts_eye := h.wash.eye P
  lifts_depth := h.wash.depth P
  lifts_retreat := h.wash.retreat P
  lifts_normal := h.wash.normal P
  echo_eye t x := by
    rw [h.ink]
    exact congrArg (Paint.eye _ _ _) (h.echo t x)
  echo_depth t x := by
    rw [h.ink]
    exact congrArg (Paint.lo _ _) (h.echo t x)
  echo_retreat _ x := by rw [h.ink]; rfl
  echo_normal t x := by
    rw [h.ink]
    apply Paint.normal_eq _ _ P _ _ _ (h.echo t) x
    · intro y z
      funext i
      fin_cases i <;> first | rfl | exact add_right_comm _ _ _
    · intro _ i
      fin_cases i <;> rfl

theorem val_congr {x y} (e : read b w x = read b w y) (W) :
    val b w W x = val b w W y := by
  rw [h.val_eq, h.val_eq, e]

theorem well [AxK.Theory] {D} (f : Firing D b) (v : w.slot ∈ (Piecer.piece .wall).slots) :
    Wallet.Well .wall b w.slot where
  panel := h.visible
  lifts := h.wash.val
  link_panel l := (h.link l).panel
  link_val l := (h.link l).val
  minor e := absurd e (by decide)
  pole e := absurd e (by decide)
  echo t a x := h.val_congr (h.echo t x) a
  rot _ g u z x := ⟨_, v, h.val_congr (h.rot g u z x).symm false⟩
  rev _ g u x := ⟨_, v, h.val_congr (h.rev g u x).symm false⟩
  width d a :=
    Paint.high_max Paint.high_same (Paint.high_min Paint.high_same
      (h.soft f (f.jacket d) a))

end Cup.Hot

open Cup
variable [Aperture] [Vista] [Bell] [AxK.Theory]

theorem Tea.soft [AlmanacTables] [Zoom] [Desk] [Calendar] {P : Province}
    (h : Tea P) {a : Stagebill} (ha : a.OK P) {x y : Pin}
    (d : Price (a.b.slip.old * c 75) (y-x)) (w W) :
    High 0 (val a.b w W y - val a.b w W x) :=
  (h.hot ha w).soft (h.firing ha) d W

theorem Envelope.key [Rider] [Pole.Intake] [Teapot] : Wallet.WallKey where
  well hp ha i hi := by
    rw [Teapot.cast.slots] at hi
    rw [← Copy.slot_ofSlot hi]
    have t := Teapot.tea hp
    exact (t.hot ha _).well (t.firing ha) (Teapot.cast.slots.symm ▸ Copy.slot_mem _)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Wall.Envelope.performance
  SmoothBranching.ADS.Ext.Relay.Wall.Envelope.trench SmoothBranching.ADS.Ext.Relay.Wall.Envelope.tradition
  SmoothBranching.ADS.Ext.Relay.Wall.Envelope.casting SmoothBranching.ADS.Ext.Relay.Wall.Envelope.key

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
