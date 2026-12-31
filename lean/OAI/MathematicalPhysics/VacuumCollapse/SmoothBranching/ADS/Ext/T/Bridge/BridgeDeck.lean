module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.BridgeTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Purse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Hull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportK
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHelpers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver.Ward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Two sides of an anchor

ADS `tglide`, stationary feedback at the first junctions. We develop it
for the two uses:

* **Private**. Several anchors in parallel; a torus solver adjusting
  the source core and physical time coordinates; the support around
  each junction must stay separate and avoid the cores.
* **Main**. One anchor; plain compact solver without changing the time
  coordinate; an additional source in the private pits that we have to
  take along, which must continue to conserve, with the very same support
  constraint.

Here we give hypotheses and targets, in a common format. So in the
main case there will just be an empty core, and in the private case no
pits.

Both output metrics solve the compact-response problem, with exact
conservation. In particular we'll be able to take them to real fields
with exact vacuum regions. But for each metric it is only on one side
that we need to use the exact solution. So we call the two perturbations
**quiet** (we use it on the negative side) and **active** (we use it on
the positive side). There can be discrepancies:

* a tiny change to the cosmological constant on the quiet side;
* a tiny change between either metric and the germ in the last anchor;
* a tiny change in preferred time coordinates between the two sides.

The gauges and sources themselves can differ much more, but only in our
neck and core or pits.

The feedback procedure is by **compact editing**, in each pass obtaining
a hot-side metric from the cold-side metric by a direct edit making the
anchor work. For the next pass we compensate the remaining hot-side error
by an initial change on the cold side. This is where the elliptic solver
and transport operators enter critically. We don't need any convergence in
this feedback loop — just that the price improvement outpaces the width loss.

Here also are preliminary constructions: zones, clipping, splitting,
and the transport-restoration loop.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith
section

open ZoomCalc Ell Ultra J.Anchor EE.Spot

variable [Request] [Design] [Forecast] [Block]

/-- The input to one solve. This includes two stress channels and the neck
part of the gauge. All fields are physical, not in screw coordinates. -/
structure Shot where
  S : KFieldM
  D : KFieldM
  H : KFieldV
  lam : K

structure Deck (ι : Type) where
  b : Purse
  /-- Cost in sensitivity of the seam solver (zero for main). -/
  tax : ℝ
  /-- Final Λ. -/
  lam : K
  rack : ι → Rack
  /-- Pit, and (disjoint from the neck) fort for protecting the cores. -/
  pit : Hy (Set (V 4))
  fort : Set (KV 4)
  /-- Initial pit stress; pit gauge. -/
  sd : KFieldM
  veil : KFieldV
  core : Shot → KFieldM
  /-- Preferred screw frame at each junction. -/
  frame : Shot → ι → Screw K

namespace Deck

variable {ι : Type} (d : Deck ι)

abbrev E := d.b.E
abbrev endWidth := 10 ^ 30 * d.b.target

def start : Shot := ⟨0, d.sd, 0, 0⟩

def gauge (X : Shot) : KFieldV :=
  d.veil + X.H

def total (X : Shot) : KFieldM :=
  d.core X + (X.S + X.D)

abbrev pitch (i : ι) (x : KV 4) :=
  (d.rack i).spine.pitch x - (d.rack i).spot.pJ

abbrev zone (i : ι) (r : ℝ) := (d.rack i).Z r

/-- Neck. -/
def neck : Set (KV 4) :=
  {x | ∃ i, |d.pitch i x| ≤ mon d.b.fee}

/-- With a little margin to the edge, margin decreasing with r. -/
def window (r : ℝ) : Set (KV 4) :=
  {x | ∃ i, |d.pitch i x| + mon r ≤ mon d.b.fee}

inductive Side
| pos | neg

def Side.has : Side → K → Prop
 | .pos, x => 0 ≤ x
 | .neg, x => x ≤ 0

/-- Single side of the neck, with margin to seam and edge. -/
def shell (s : Side) (r : ℝ) : Set (KV 4) :=
  {x | ∃ i, |d.pitch i x| + mon r ≤ mon d.b.fee ∧
    mon r ≤ |d.pitch i x| ∧ s.has (d.pitch i x)}

def Allows (w : ℝ) : Prop :=
  d.b.fee ≤ w ∧ w ≤ d.endWidth

/-- Input to one solve; we use this in an internal iteration, so no
conservation assumptions. -/
structure Valid (w : ℝ) (X : Shot) : Prop where
  width : d.Allows w
  seam : KSourceM w X.S
  pit : KSourceM w X.D
  gauge : KSourceV w X.H
  lam : X.lam = 0 ∨ X.lam = d.lam
  seam_sub : Function.support X.S ⊆ d.neck
  pit_sub : Function.support X.D ⊆ hull d.pit
  gauge_sub : Function.support X.H ⊆ d.neck
  seam_price : Price (1.77 * d.E) X.S
  pit_price : Price (1.77 * d.E) (X.D - d.sd)
  gauge_price : Price (1.77 * d.E) X.H

variable [KRespond]

/-- The solver's metric. Version with core held fixed. -/
def frozen (C : KFieldM) (X : Shot) : KFieldM :=
  kcr hZ Atlas.spin X.lam (C + (X.S + X.D)) (d.gauge X)

def field (X : Shot) : KFieldM :=
  d.frozen (d.core X) X

def view (X : Shot) (i : ι) : KFieldM :=
  (d.frame X i).pull (d.field X)

/-- Both channels conservatively coupled back to the metric. -/
structure Done (w : ℝ) (X : Shot) : Prop extends d.Valid w X where
  seam_div : divDen (d.field X) X.S = 0
  pit_div : divDen (d.field X) X.D = 0

/-- Output shots of a campaign. -/
structure Bridged [Oracle] (quiet active : Shot) : Prop where
  neg : d.Done d.endWidth quiet
  pos : d.Done d.endWidth active
  pos_support : Function.support quiet.S ⊆ d.shell .pos d.endWidth
  neg_support : Function.support active.S ⊆ d.shell .neg d.endWidth
  empty : quiet.H = 0
  lam : quiet.lam = d.lam
  zero : active.lam = 0
  frame (i) : Screw.Close (d.b.top / 2) (d.frame quiet i) (d.frame active i)
  earned (i) :
    ∃ k, Good (d.rack i) .tanner k ∧
      k.w ≤ d.endWidth ∧ k.lam = 0 ∧
      Close (d.zone i d.endWidth) (d.b.top / 2) k.cold (d.view quiet i) ∧
      Close (d.zone i d.endWidth) (d.b.top / 2) k.hot (d.view active i)

/-! ## Deck validity -/

/-- Spatial room about each seam. -/
abbrev berth (i : ι) : Set (KV 4) := d.zone i (d.b.fee / 10)

/-- Inputs to the feedback calculation. -/
structure Qualified : Prop where
  budget : d.b.Good
  tax : 0 ≤ d.tax
  cheap : d.tax ≤ 0.001 * d.E
  lam : Price d.b.top d.lam

  par (i) : (d.rack i).p = d.b.par
  valid (i) : (d.rack i).Valid
  fee (i) : toll * (d.rack i).ε ≤ d.b.fee
  zero (i) : (d.rack i).lam = 0
  ann (i) : d.berth i ⊆ kSourceAnn
  tube (i) : d.berth i ⊆ (d.rack i).spine.tube
  pitch_sep {i j} : i ≠ j → Disjoint (d.berth i) (d.berth j)
  pit_sep (i) : Disjoint (d.berth i) (hull d.pit)
  fort_sep (i) : Disjoint (d.berth i) d.fort
  wall : d.fort ⊆ kBelt

  start : d.Done d.b.fee d.start
  terminal : Ev (Terminal d.pit)
  /-- In the case with solver cost, there is no pit source. -/
  initial : KY hZ (0.42 * hVal + d.tax) d.sd
  veil : KSourceV d.b.fee d.veil
  hidden : Function.support d.veil ⊆ hull d.pit
  gauge : KY1 hZ hVal d.veil
  aligned (i) : Set.EqOn (d.view d.start i) (d.rack i).spine.gCart (d.berth i)
  mild (i) : (d.frame d.start i).Mild

  /-- Core solver. -/
  source {w X} : d.Valid w X → KSourceM w (d.core X)
  inside {w X} : d.Valid w X → Function.support (d.core X) ⊆ d.fort
  size {w X} : d.Valid w X → KY hZ (0.42 * hVal) (d.core X)
  recovers {w X} : d.Done w X → Set.EqOn (divDen (d.field X) (d.core X)) 0 kBelt
  lip {w p X Y} :
    d.Valid w X → d.Valid w Y →
    KY hZ p (X.S - Y.S) →
    KY hZ p (X.D - Y.D) →
    Price p (X.H - Y.H) →
    Price p (X.lam - Y.lam) →
    KY hZ (p - d.tax) (d.core X - d.core Y) ∧
      ∀ i, Screw.Close (p - d.tax) (d.frame X i) (d.frame Y i)
  edit {w X Y} :
    d.Valid w X → d.Valid w Y →
    Set.EqOn (d.frozen (d.core X) Y) (d.field X) d.fort →
    d.core Y = d.core X ∧ d.frame Y = d.frame X

/-- Transport geometry, used once per restoration with just one side.
The transport paths are offered for sources with sufficient margin.
Transport can lose this margin but will keep a (much smaller) margin.
See `PathZone` for the conditions on raw witnesses.
-/
def Routes [Respond] : Prop :=
  ∀ r, d.b.Allowed r → ∀ s : Side, ∃ W D,
    PathZone hZ Atlas.spin (10 ^ 20 * r) W D (d.field d.start) ∧
    d.shell s r ⊆ hull W ∧ hull W ⊆ d.shell s (2 * r)

end Deck
end

/-!
## Zones and shells

We budget a loss `fee` when applying pitch Lipschitz continuity, including
off the annulus. In particular the zone cut out by a pitch disc at any
`r ≥ fee` contains through a whole width `2r`.

For the shells where the stress is supported, we also give lift-gluing
and side-separation properties.
-/

section
namespace Deck

open ZoomCalc Ell J.Anchor

variable [Request] [Design] [Forecast] [Block]
variable {ι : Type} {d : Deck ι}
variable {r r' : ℝ} {i j : ι} {x y : KV 4} {s : Side}

lemma mem_zone : x ∈ d.zone i r ↔ High r (d.pitch i x) := Iff.rfl

lemma zone_anti (h : r ≤ r') : d.zone i r' ⊆ d.zone i r :=
  fun _ hx => (mem_zone.mp hx).mono h

/-- Central part of the neck. -/
def center (d : Deck ι) := {x | ∃ i, x ∈ d.zone i d.b.fee}

lemma zone_center (h : d.b.fee ≤ r) : d.zone i r ⊆ d.center :=
  fun _ hx => ⟨_, zone_anti h hx⟩

lemma center_neck : d.center ⊆ d.neck :=
  fun _ ⟨i, hx⟩ => ⟨i, (mem_zone.mp hx).abs_lt_mon.le⟩

lemma shell_window : d.shell s r ⊆ d.window r :=
  fun _ ⟨i, hx, _⟩ => ⟨i, hx⟩

omit [Forecast] in
private lemma left_end {a b : K} (h : a + mon r ≤ b) : a ≤ b :=
  (le_add_of_nonneg_right (mon_pos r).le).trans h

lemma window_neck : d.window r ⊆ d.neck :=
  fun _ ⟨i, hx⟩ => ⟨i, left_end hx⟩

lemma shell_neck : d.shell s r ⊆ d.neck :=
  shell_window.trans window_neck

lemma shell_mono (h : r ≤ r') : d.shell s r ⊆ d.shell s r' :=
  fun _ ⟨i, h₁, h₂, hs⟩ =>
    have hm := mon_strictAnti.antitone h
    ⟨i, (add_le_add_right hm _).trans h₁, hm.trans h₂, hs⟩

lemma center_window (h : d.b.fee < r) : d.center ⊆ d.window r :=
  fun _ ⟨i, hx⟩ =>
    ⟨i, (le_abs_self _).trans (((mem_zone.mp hx).abs.add
      ((Price.mon _).high h)).abs_lt_mon.le)⟩

def shells (d : Deck ι) (r : ℝ) := d.shell .pos r ∪ d.shell .neg r

lemma mem_shells (hx : x ∈ d.window r)
    (hr : r' < r) (hz : ∀ i, x ∉ d.zone i r') : x ∈ d.shells r := by
  obtain ⟨i, hx⟩ := hx
  have hm : mon r ≤ |d.pitch i x| :=
    le_of_not_gt fun h => hz i ((Price.of_mon h.le).high hr)
  exact (le_total 0 (d.pitch i x)).imp (fun h => ⟨i, hx, hm, h⟩)
    (fun h => ⟨i, hx, hm, h⟩)

namespace Qualified
variable [KRespond] (g : d.Qualified)
include g

lemma fee_pos : 0 < d.b.fee := by price [g.budget.bottom]

lemma pitch_berth (hx : |d.pitch i x| ≤ mon d.b.fee) : x ∈ d.berth i :=
  (Price.of_mon hx).high (by rarith [g.fee_pos])

lemma unique (hx : x ∈ d.berth i) (hx' : x ∈ d.berth j) : i = j :=
  of_not_not (fun h => Set.disjoint_left.mp (g.pitch_sep h) hx hx')

lemma neck_berth (hx : x ∈ d.neck) : ∃ i, x ∈ d.berth i :=
  let ⟨_, hx⟩ := hx
  ⟨_, g.pitch_berth hx⟩

lemma zone_berth (h : d.b.fee ≤ r) : d.zone i r ⊆ d.berth i :=
  zone_anti (by rarith [g.fee_pos, h])

lemma neck_ann : d.neck ⊆ kSourceAnn :=
  fun _ hx =>
    let ⟨i, hx⟩ := g.neck_berth hx
    g.ann i hx

lemma neck_pit : Disjoint d.neck (hull d.pit) :=
  Set.disjoint_left.mpr fun _ hx =>
    let ⟨i, hx⟩ := g.neck_berth hx
    Set.disjoint_left.mp (g.pit_sep i) hx

lemma neck_fort : Disjoint d.neck d.fort :=
  Set.disjoint_left.mpr fun _ hx =>
    let ⟨i, hx⟩ := g.neck_berth hx
    Set.disjoint_left.mp (g.fort_sep i) hx

lemma rack_cost (i) : (d.rack i).ε < d.b.fee := by
  have := g.fee i
  unfold toll at this
  rarith [this, (g.valid i).pos]

lemma pitch_lifts (i) : Lifts (d.pitch i) :=
  (g.valid i).spine.pitch_lifts.sub (.const _)

lemma pitch_time (i t x) : d.pitch i (AxK.shiftT t x) = d.pitch i x :=
  congrArg (· - _) ((g.valid i).spine.pitch_time ..)

lemma pitch_rot (i z x) : d.pitch i (AxK.rot z x) = d.pitch i x :=
  congrArg (· - _) ((g.valid i).spine.pitch_rot ..)

lemma pitch_rev (i x) : d.pitch i (AxK.rev x) = d.pitch i x :=
  congrArg (· - _) ((g.valid i).spine.pitch_rev ..)

lemma pitch_diff (i) (hy : y ∈ disc r' x) (hr : r + d.b.fee ≤ r') :
    High r (d.pitch i y - d.pitch i x) := by
  rw [pitch, pitch, sub_sub_sub_cancel_right]
  have sp := (g.valid i).spine
  have h := sp.pitch_lip y x (mon r') fun j => ((mem_disc.mp hy).apply j).abs_lt_mon.le
  rw [div_eq_mul_inv] at h
  exact (((Price.ofNat 100).mul (Price.mon _)).mul sp.len.inv).high
    (by rarith [hr, g.rack_cost i]) |>.of_abs_le (h.trans (le_abs_self _))

lemma zone_disc (hx : x ∈ d.zone i r) (hr : r + d.b.fee ≤ r') :
    disc r' x ⊆ d.zone i r := by
  intro y hy
  rw [mem_zone, ← sub_add_cancel (d.pitch i y) (d.pitch i x)]
  exact (g.pitch_diff i hy hr).add hx

lemma berth_disc (hx : x ∈ d.berth i) (hr : 2 * d.b.fee ≤ r) :
    disc r x ⊆ d.berth i :=
  g.zone_disc hx (by rarith [hr, g.fee_pos])

lemma center_disc (hx : x ∈ d.center) (hr : 2 * d.b.fee ≤ r) :
    disc r x ⊆ d.center :=
  let ⟨i, hx⟩ := hx
  fun _ hy => ⟨i, g.zone_disc hx (by rarith [hr]) hy⟩

lemma shell_not_zone (hx : x ∈ d.shell s r) (hr : d.b.fee ≤ r) (i) :
    x ∉ d.zone i r := by
  obtain ⟨j, hx, hp, _⟩ := hx
  intro hj
  obtain rfl := g.unique (g.pitch_berth (left_end hx)) (g.zone_berth hr hj)
  exact (mem_zone.mp hj).abs_lt_mon.not_ge hp

lemma shell_sep (hx : x ∈ d.shell .pos r) (hy : y ∈ d.shell .neg r)
    (hr : d.b.fee ≤ r) : y ∉ disc (2*r) x := by
  obtain ⟨i, hx, hp, hs⟩ := hx
  obtain ⟨j, hy, _, hs'⟩ := hy
  intro h
  obtain rfl := g.unique (g.berth_disc (g.pitch_berth (left_end hx))
    (mul_le_mul_of_nonneg_left hr zero_le_two) h) (g.pitch_berth (left_end hy))
  have hd : High r (d.pitch i y - d.pitch i x) :=
    g.pitch_diff _ h (by rarith [hr])
  rw [abs_of_nonneg hs] at hp
  exact hd.sub_symm.abs_lt_mon.not_ge
    ((hp.trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hs'))).trans (le_abs_self _))

lemma shells_disjoint (hr : d.b.fee ≤ r) :
    Disjoint (d.shell .pos r) (d.shell .neg r) :=
  Set.disjoint_left.mpr fun _ hx hy => g.shell_sep hx hy hr mem_disc_self

lemma gaps [Finite ι] (s : Side) (r : ℝ) :
    DetectOn Set.univ (fun x => x ∉ d.shell s r) := by
  change DetectOn _ (fun _ => ¬ ∃ _, _ ∧ _ ∧ s.has _)
  simp only [not_exists, not_and_or, not_le]
  refine .forall_finite fun i => .or ?_ (.or ?_ ?_)
  · exact .lt (.const _) ((g.pitch_lifts i).abs.add (.const _))
  · exact .lt (g.pitch_lifts i).abs (.const _)
  cases s <;> simp only [Side.has, not_le]
  · exact .lt (g.pitch_lifts i) (.const _)
  · exact .lt (.const _) (g.pitch_lifts i)

end Qualified
end Deck
end

/-!
## Extending the jump

Take local symmetric toric reversible tensors known on zones at r/8 cut.
Extend globally paying width r (and retaining the germs at r/4 cut).
We cut off in the rack pitch coordinates, so that the transition is
itself narrow (in pitch) about the seam.
-/

section
namespace Deck

open ZoomCalc Ell J.Anchor

section
variable [Zoom]

/-- Width r local symmetric etc tensor field. -/
structure Local (U : Set (KV 4)) (r : ℝ) (g : KFieldM) : Prop where
  lifts : LiftsOn g U
  hol : ∀ x ∈ U, Hol g (disc r x)
  symm : ∀ x ∈ U, (g x).IsSymm
  toric : ∀ x ∈ U, AxK.ToricAt g x
  rev : ∀ x ∈ U, AxK.ReversibleAt g x

namespace Bell

open ZoomCalc.K (smoothTransition)

private def bell (z : K) : K :=
  smoothTransition (1-z) * smoothTransition (1 - -z)

private lemma price (z) : Price 0 (bell z) :=
  (zero_add (0 : ℝ)) ▸ (Price.smoothTransition _).mul (Price.smoothTransition _)

private lemma one {z} (h : High 0 z) : bell z = 1 := by
  have eq (z : K) (h : High 0 z) : smoothTransition (1-z) = 1 :=
    K.smoothTransition.one_of_small (by rwa [sub_sub_cancel])
  rw [bell, eq _ h, eq _ h.neg, one_mul]

private lemma support {z} (h : bell z ≠ 0) : |z| ≤ 1 := by
  by_contra! he
  apply h
  rw [bell]
  rcases lt_abs.mp he with p|p
  · rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr p.le), zero_mul]
  · rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr p.le), mul_zero]

private lemma lifts : Lifts bell :=
  ((LiftsOn.const 1).sub .id).smoothTransition.mul
    ((LiftsOn.const 1).sub LiftsOn.id.neg).smoothTransition

private lemma hol [ElemTheory] (z : K) : Hol bell (disc 0 z) := by
  have hz (z : K) : Hol (fun y => smoothTransition (1-y)) (disc 0 z) := by
    refine (hol_smoothTransition (1-z)).comp ((Hol.const 1).sub .id) ?_
    intro y hy
    rw [mem_disc, sub_sub_sub_cancel_left]
    exact (mem_disc.mp hy).sub_symm
  refine (hz z).mul ((hz (-z)).comp Hol.id.neg ?_)
  intro y hy
  rw [mem_disc, neg_sub_neg]
  exact (mem_disc.mp hy).sub_symm

end Bell
end

variable [Request] [Design] [Forecast] [Block]
variable {ι : Type} {d : Deck ι} {r p : ℝ} {i : ι} {x : KV 4}

namespace Qualified

private def mask (d : Deck ι) (i : ι) (r : ℝ) (x : KV 4) :=
  Bell.bell (d.pitch i x / mon (r/4))

private lemma mask_one (hx : x ∈ d.zone i (r/4)) : mask d i r x = 1 := by
  have h := (mem_zone.mp hx).div (ExactPrice.mon (r/4)).low
  rw [sub_self] at h
  exact Bell.one h

private lemma mask_price (h : mask d i r x ≠ 0) : Price (r/4) (d.pitch i x) := by
  have p := mon_pos (r/4)
  have s := Bell.support h
  rw [abs_div, abs_of_pos p, div_le_one p] at s
  exact Price.of_mon s

private def clip (d : Deck ι) (i : ι) (r : ℝ) (j : KFieldM) (x : KV 4) :=
  mask d i r x • j x

variable {j : KFieldM}

private lemma clip_price (h : clip d i r j x ≠ 0) : Price (r/4) (d.pitch i x) :=
  mask_price fun he => h (by rw [clip, he, zero_smul])

variable [KRespond] (g : d.Qualified) (hr : 8 * d.b.fee ≤ r)
include g hr

private lemma mask_zone (h : mask d i r x ≠ 0) : x ∈ d.zone i (r/8) :=
  (mask_price h).high (by rarith [g.fee_pos, hr])

private lemma clip_sub (h : clip d i r j x ≠ 0) : x ∈ d.zone i (r/8) :=
  (clip_price h).high (by rarith [g.fee_pos, hr])

private lemma berth₈ : d.zone i (r/8) ⊆ d.berth i :=
  g.zone_berth (by rarith [hr])

private lemma mask_hol [ElemTheory] (hx : x ∈ d.zone i (r/8)) :
    Hol (mask d i r) (disc r x) := by
  have hp := (g.valid i).spine.pitch_reg.hol x (g.tube i (g.berth₈ hr hx))
  have ph : Hol (d.pitch i) (disc r x) :=
    (hp.mono (disc_anti (by rarith [g.rack_cost i, g.fee_pos, hr]))).sub (Hol.const _)
  unfold mask
  simp only [div_eq_mul_inv _ (mon (r/4))]
  refine (Bell.hol (d.pitch i x / mon (r/4))).comp (ph.mul (Hol.const _)) ?_
  intro y hy
  change High 0 (d.pitch i y * _ - _)
  rw [← div_eq_mul_inv, ← sub_div]
  have h := g.pitch_diff i hy (r := r/4) (by rarith [hr, g.fee_pos])
  simpa only [sub_self] using h.div (ExactPrice.mon (r/4)).low

omit hr in
private lemma lifts_mask : Lifts (mask d i r) := by
  unfold mask
  simp only [div_eq_mul_inv _ (mon (r/4))]
  exact Bell.lifts.comp ((g.pitch_lifts i).mul (.const _)) (fun _ _ => trivial)

variable (hj : Local (d.zone i (r/8)) r j)
include hj

private lemma lifts_clip : Lifts (clip d i r j) := by
  refine LiftsOn.glue₂ (.high (g.pitch_lifts i) (r/8))
    (.not_price (g.pitch_lifts i) (r/4)) ?_ ?_ ?_
  · intro x _
    exact or_not_of_imp fun h => h.high (by rarith [hr, g.fee_pos])
  · exact (((g.lifts_mask).mono (Set.subset_univ _)).smul
      (hj.lifts.mono (fun _ h => h.2)))
  · exact (LiftsOn.const 0).congr fun _ hx =>
      (not_ne_iff.mp (mt clip_price hx.2)).symm

private lemma hol_clip [ElemTheory] : Hol (clip d i r j) (disc r x) := by
  by_cases hx : x ∈ d.zone i (r/8)
  · exact (g.mask_hol hr hx).smul (hj.hol x hx)
  · refine (Hol.const 0).congr fun y hy => (not_ne_iff.mp fun h => hx ?_).symm
    exact g.zone_disc (g.clip_sub hr h) (by rarith [hr, g.fee_pos]) (mem_disc.mp hy).sub_symm

omit hj in
private lemma equiv_clip {y} (hp : d.pitch i y = d.pitch i x) (L R : KMat 4 4)
    (eq : x ∈ d.zone i (r/8) → j y = L * j x * R) :
    clip d i r j y = L * clip d i r j x * R := by
  have e : mask d i r y = mask d i r x := by unfold mask; rw [hp]
  rw [clip, e, clip, Matrix.mul_smul, Matrix.smul_mul]
  by_cases h : mask d i r x = 0
  · rw [h, zero_smul, zero_smul]
  · rw [eq (g.mask_zone hr h)]

variable [ElemTheory]

private lemma source_clip : KSourceM r (clip d i r j) where
  lifts := g.lifts_clip hr hj
  hol _ := g.hol_clip hr hj
  symm x := by
    by_cases h : mask d i r x = 0
    · rw [clip, h, zero_smul]; exact Matrix.isSymm_zero
    · exact (hj.symm x (g.mask_zone hr h)).smul _
  toric x := by
    refine ⟨fun t => ?_, fun z => g.equiv_clip hr (g.pitch_rot i z x) _ _
      (fun h => (hj.toric x h).axial z)⟩
    simpa only [one_mul, mul_one] using g.equiv_clip (j := j) hr
      (g.pitch_time i t x) 1 1 (fun h => by rw [one_mul, mul_one]; exact (hj.toric x h).time t)
  rev x := g.equiv_clip hr (g.pitch_rev i x) _ _ (hj.rev x)
  support := fun _ h => g.ann i (g.berth₈ hr (g.clip_sub hr h))

omit hj

omit g hr [Forecast] [KRespond] [ElemTheory] in
private lemma source_sum {F : ι → KFieldM} (h : ∀ i, KSourceM r (F i)) (s : Finset ι) :
    KSourceM r (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- Extension from all stations. -/
theorem extend [Finite ι] (f : ι → KFieldM)
    (hf : ∀ i, Local (d.zone i (r/8)) r (f i))
    (hp : ∀ i x, x ∈ d.zone i (r/8) → Price p (f i x)) :
    ∃ k, KSourceM r k ∧ Price p k ∧ Function.support k ⊆ d.center ∧
      ∀ i, Set.EqOn k (f i) (d.zone i (r/4)) := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨∑ i, clip d i r (f i), source_sum (fun i => g.source_clip hr (hf i)) _,
    .sum (fun i _ => price_pi_iff.mpr fun x => ?_), ?_, ?_⟩
  · by_cases h : clip d i r (f i) x = 0
    · rw [h]; exact .zero
    rw [← zero_add p]
    exact (Bell.price _).smul (hp i x (g.clip_sub hr h))
  · refine Function.support_subset_iff'.mpr fun x hx => ?_
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun _ _ => not_ne_iff.mp fun h =>
      hx (zone_center (by rarith [hr]) (g.clip_sub hr h))
  · intro i x hx
    have b := g.zone_berth (by rarith [hr, g.fee_pos]) hx
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [clip, mask_one hx, one_smul]
    · intro j _ e
      exact not_ne_iff.mp fun h => e (g.unique (g.berth₈ hr (g.clip_sub hr h)) b)
    · exact fun h => (h (Finset.mem_univ _)).elim

end Qualified
end Deck
end

/-!
## Splitting off the positive side

A stress supported in the shells is available separately on either side,
with conservation. The polarity of a possible nonzero value is determined
even locally throughout a price disc.

Here we extract the positive-side component, usually expected to have
higher price.
-/

section
namespace Deck

open ZoomCalc Ell J.Anchor

variable [Request] [Design] [Forecast] [Block]
variable {ι : Type} {d : Deck ι}

open EE.Spot

/-- Positive-side part of a stress supported in the shells. -/
def plus (d : Deck ι) (r : ℝ) (S : KFieldM) : KFieldM :=
  (d.shell .pos r).indicator S

variable {r : ℝ} {S : KFieldM}

lemma plus_support : Function.support (d.plus r S) ⊆ d.shell .pos r :=
  Function.support_subset_iff'.mpr fun _ hx => Set.indicator_of_notMem hx _

lemma plus_apply {x} (hx : x ∈ d.shell .pos r) : d.plus r S x = S x :=
  Set.indicator_of_mem hx _

lemma plus_price {p : ℝ} (h : ∀ x ∈ d.shell .pos r, Price p (S x)) :
    Price p (d.plus r S) := by
  rw [price_pi_iff]
  intro x
  by_cases hx : x ∈ d.shell .pos r
  · rw [plus_apply hx]; exact h x hx
  · unfold plus; rw [Set.indicator_of_notMem hx]; exact .zero

lemma plus_off (hs : Function.support S ⊆ d.shells r) {x} (hx : x ∉ d.shell .neg r) :
    d.plus r S x = S x := by
  by_cases h : x ∈ d.shell .pos r
  · exact plus_apply h
  unfold plus; rw [Set.indicator_of_notMem h]
  exact (not_ne_iff.mp (fun he => h ((hs he).resolve_right hx))).symm

lemma minus_support (hs : Function.support S ⊆ d.shells r) :
    Function.support (S - d.plus r S) ⊆ d.shell .neg r :=
  Function.support_subset_iff'.mpr fun _ hx => sub_eq_zero.mpr (plus_off hs hx).symm

private lemma congr_indicator {x y} (h : ∀ i, d.pitch i y = d.pitch i x)
    {f : KMat 4 4 → KMat 4 4} (hf : f 0 = 0) (hs : S y = f (S x)) :
    d.plus r S y = f (d.plus r S x) := by
  have e : y ∈ d.shell .pos r ↔ x ∈ d.shell .pos r := by
    simp only [shell, Set.mem_ofPred_eq, h]
  by_cases hx : x ∈ d.shell .pos r
  · rw [plus_apply hx, plus_apply (e.mpr hx)]
    exact hs
  · rw [plus, Set.indicator_of_notMem (mt e.mp hx), Set.indicator_of_notMem hx, hf]

namespace Qualified

variable [KRespond] (g : d.Qualified) (hr : d.b.fee ≤ r)
  (hs : Function.support S ⊆ d.shells r)
include g hr hs

private lemma plus_local (x) :
    Set.EqOn (d.plus r S) S (disc (2*r) x) ∨ Set.EqOn (d.plus r S) 0 (disc (2*r) x) := by
  by_cases he : ∃ y ∈ d.shell .pos r, y ∈ disc (2*r) x
  · obtain ⟨y, hy, hyx⟩ := he
    rw [← disc_eq hyx]
    exact .inl fun _ hz => plus_off hs fun hn => g.shell_sep hy hn hr hz
  · exact .inr fun z hz => Set.indicator_of_notMem (fun h => he ⟨z, h, hz⟩) _

lemma plus_source [Finite ι] (h : KSourceM r S) : KSourceM (2*r) (d.plus r S) where
  symm x := by
    by_cases hx : x ∈ d.shell .pos r
    · rw [plus_apply hx]; exact h.symm x
    · rw [plus, Set.indicator_of_notMem hx]; exact Matrix.isSymm_zero
  toric x := ⟨
    fun t => congr_indicator (f := id) (fun i => g.pitch_time i t x)
      rfl ((h.toric x).time t),
    fun z => congr_indicator (f := fun v => AxK.rotM z * v * (AxK.rotM z).transpose)
      (fun i => g.pitch_rot i z x) (by simp) ((h.toric x).axial z)⟩
  rev x := congr_indicator (f := fun v => AxK.revM * v * AxK.revM)
    (fun i => g.pitch_rev i x) (by simp) (h.rev x)
  support := plus_support.trans (shell_neck.trans g.neck_ann)
  lifts := by
    refine LiftsOn.glue₂ (g.gaps .pos r) (g.gaps .neg r) ?_ ?_ ?_
    · intro x _
      exact or_iff_not_imp_left.mpr fun hx =>
        Set.disjoint_left.mp (g.shells_disjoint hr) (not_not.mp hx)
    · exact (LiftsOn.const 0).congr (fun x hx => (Set.indicator_of_notMem hx.2 S).symm)
    · exact (h.lifts.mono (Set.subset_univ _)).congr fun _ hx => (plus_off hs hx.2).symm
  hol x := by
    rcases g.plus_local hr hs x with e|e
    · have hr2 : r ≤ 2*r := by rw [two_mul]; exact le_add_of_nonneg_right (g.fee_pos.le.trans hr)
      exact ((h.hol x).mono (disc_anti hr2)).congr e.symm
    · exact (Hol.const 0).congr e.symm

lemma plus_conserves [Finite ι] [Cal.ZoomTheory] (h : KSourceM r S)
    {m : KFieldM} (hm : divDen m S = 0) :
    divDen m (d.plus r S) = 0 := by
  funext x
  have l := divDen_linear m
  have n : Cal.niceM (d.plus r S) x :=
    Cal.niceM_zoom.mpr ⟨_, (g.plus_source hr hs h).hol x⟩
  have transfer (T : KFieldM) (e : Set.EqOn (d.plus r S) T (disc (2*r) x)) :=
    l.congr n (Filter.eventually_of_mem (disc_mem_nhdsZ _) e)
  rcases g.plus_local hr hs x with e|e
  · rw [transfer _ e, hm]
  · exact (transfer _ e).trans (l.zero x)

end Qualified
end Deck
end

/-!
## Completeness in Y

The space of K-sources, with a fixed width, is sequentially closed in
price. We can work with contraction in Y (two channels with different
supports and target prices). Y bounds prices, but with 0.45h possible
loss converting. Two iterations stacking 0.3h gain each suffice.
-/

section
open ZoomCalc Ell
open Filter

variable [Request] [Design] [Block] {w p q : ℝ}

theorem hVal_pos : 0 < hVal := by price []

theorem y_mono {E : Type} [Prices E] {f : KV 4 → E}
    (h : KY hZ p f) (hq : q ≤ p) : KY hZ q f :=
  fun _ hx _ hr => (h _ hx _ hr).mono (sub_le_sub_right hq _)

theorem price_y [AxK.Theory] {E : Type} [Prices E] {f : KV 4 → E}
    (h : Price p f) : KY hZ p f :=
  fun _ hx _ hr =>
    have h0 := Radius.nonneg hr (mon_pos _).le hx ((Price.mon _).mono hVal_pos.le)
    (h.apply _).mono (sub_le_self _ (div_nonneg h0 zero_le_two))

theorem y_price {E : Type} [Prices E] [AddCommGroup E] [PriceGroup E]
    {f : KV 4 → E} (h : KY hZ p f) (hs : Function.support f ⊆ kSourceAnn) :
    Price (p - 0.45 * hVal) f := by
  rw [price_pi_iff]
  intro x
  by_cases hx : f x = 0
  · rw [hx]; exact .zero
  obtain ⟨r, hr⟩ := Radius.total (mon_pos hVal) x
  apply (h x (kSourceAnn_subset (hs hx)) r hr).mono
  have hr' := Radius.le_of_low hr (mon_pos _).le (ExactPrice.mon _).low
  linarith only [hr']

/-- A supported correction channel at target price. -/
structure Channel where
  zone : Set (KV 4)
  price : ℝ

namespace Channel

structure OK (c : Channel) (w : ℝ) (B : KFieldM) : Prop where
  src : KSourceM w B
  zone : Function.support B ⊆ c.zone
  ky : KY hZ c.price B

variable {c : Channel} {B C : KFieldM}

theorem OK.price (h : c.OK w B) : Price (c.price - 0.45 * hVal) B :=
  y_price h.ky h.src.support

theorem OK.price_sub (h : c.OK w B) (h' : c.OK w C) (hy : KY hZ p (B-C)) :
    Price (p - 0.45 * hVal) (B-C) :=
  y_price hy ((Function.support_sub _ _).trans (Set.union_subset h.src.support h'.src.support))

theorem OK.closed [ArcTheory] {s : ℕ → KFieldM} (hs : ∀ n, c.OK w (s n)) (h : Convs s B) :
    c.OK w B where
  src := Solver.lim_source h (fun n => (hs n).src)
  zone := Solver.lim_support h (fun n => (hs n).zone)
  ky _ hx _ hr :=
    (h.limZ.apply _).price (.of_forall fun n => (hs n).ky _ hx _ hr)

end Channel

variable {ι : Type}

def pool (w : ℝ) (c : ι → Channel) : Set (ι → KFieldM) :=
  {B | ∀ i, (c i).OK w (B i)}

theorem zero_pool {c : ι → Channel} (h : KSourceM w 0) : 0 ∈ pool w c :=
  fun _ => ⟨h, fun _ hs => (hs rfl).elim, fun _ _ _ _ => Price.zero⟩

/-- Two-step contraction. -/
theorem fix_pool [AxK.Theory] [ArcTheory] {c : ι → Channel}
    (hc : ∀ i, 0 ≤ (c i).price) (F : (ι → KFieldM) → (ι → KFieldM))
    (hne : (pool w c).Nonempty) (hm : Set.MapsTo F (pool w c) (pool w c))
    (hl : ∀ X ∈ pool w c, ∀ Y ∈ pool w c, ∀ p,
      (∀ i, KY hZ p (X i - Y i)) → ∀ i, KY hZ (p + 0.3 * hVal) (F X i - F Y i)) :
    ∃ X ∈ pool w c, F X = X := by
  let G X := F (F X)
  have b : BasinZ G (pool w c) := by
    refine ⟨hne, .of_closed (fun _ _ hs h i =>
      Channel.OK.closed (fun n => hs n i) (h.limZ.apply i)), ?_,
      fun _ h => hm (hm h), 0.1 * hVal, by price [], ?_⟩
    · intro X hx Y hy
      exact ⟨0 - 0.45 * hVal, price_pi_iff.mpr fun i =>
        ((hx i).price.sub (hy i).price).mono (sub_le_sub_right (hc i) _)⟩
    intro X hx Y hy p hp
    have h := hl _ hx _ hy _ (fun i => price_y (hp.apply i))
    have h' := hl _ (hm hx) _ (hm hy) _ h
    exact price_pi_iff.mpr fun i =>
      ((hm (hm hx) i).price_sub (hm (hm hy) i) (h' i)).mono (by price [])
  exact ⟨_, b.mem, b.uniq (hm b.mem) b.mem (congrArg F b.fixed) b.fixed⟩

end

/-!
## Transport-restoration loop

One of two mechanisms in the feedback pass-through. Here we seek
conservation of a given source by a supported correction. A channel
has its own domain and nominal geometry for stress transport and its
own gain requirement. (Seam channel: expensive transport operator and
high gain required. Private-pits channel: cheap transport operator but
only low gain possible.) They are coupled by feedback of the metric.

We work around an old metric in which we have very high conservation
precision. The metric perturbations need only the stated bounds on
connection coefficients. Crucially the Lipschitz-through-prices
requirement is in Y.
-/

open ZoomCalc Ell EE.Spot Ultra

section
variable [Zoom] {p q w : ℝ} {g g' g'' : KFieldM}

/-- Connection registration. -/
def Track (p : ℝ) (g g' : KFieldM) : Prop :=
  ∀ x ∈ kBelt, Price p (christ g x - christ g' x)

namespace Track

lemma refl : Track p g g :=
  fun _ _ => by rw [sub_self]; exact .zero

lemma symm (h : Track p g g') : Track p g' g :=
  fun x hx => (h x hx).sub_symm

lemma trans (h : Track p g g') (h' : Track p g' g'') : Track p g g'' :=
  fun x hx => (h x hx).sub_trans (h' x hx)

lemma mono (h : Track p g g') (hq : q ≤ p) : Track q g g' :=
  fun x hx => (h x hx).mono hq

end Track

private theorem div_pair (S : KFieldM) (g g' : KFieldM) (x i) :
    (divDen g S - divDen g' S) x i =
      ∑ a, ∑ b, (christ g x - christ g' x) i a b * (S x) a b := by
  simp only [Pi.sub_apply, divDen, EE.divDen, sub_mul, Finset.sum_sub_distrib,
    add_sub_add_left_eq_sub]

variable {S T : KFieldM}

/-- Difference operator has no support leak. -/
theorem support_div_pair (S : KFieldM) (g g' : KFieldM) :
    Function.support (divDen g S - divDen g' S) ⊆ Function.support S := by
  intro x hx he
  apply hx
  funext i
  simp only [div_pair, he, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

theorem Track.div {h : K} (t : Track p g g') (hs : KY h q S) :
    KY h (p + q) (divDen g S - divDen g' S) := by
  intro x hx r hr
  rw [price_pi_iff, add_sub_assoc]
  intro i
  rw [div_pair]
  exact .sum fun a _ => .sum fun b _ =>
    ((((t x hx).apply i).apply a).apply b).mul ((hs x hx r hr).entry a b)

lemma nice_src (h : KSourceM w S) (x) : Cal.niceM S x :=
  Cal.niceM_zoom.mpr ⟨_, h.hol x⟩

variable [Cal.ZoomTheory]

theorem div_add (g : KFieldM) (hs : KSourceM w S) (ht : KSourceM w T) :
    divDen g (S + T) = divDen g S + divDen g T :=
  funext fun x => (divDen_linear g).add (nice_src hs x) (nice_src ht x)

theorem div_sub (g : KFieldM) (hs : KSourceM w S) (ht : KSourceM w T) :
    divDen g (S - T) = divDen g S - divDen g T :=
  funext fun x => (divDen_linear g).sub (nice_src hs x) (nice_src ht x)

end

variable [Request] [Design] [Block]

/-- Qualitative regularity used on both the nominal metric and actual. -/
def Admits (w : ℝ) (g : KFieldM) : Prop :=
  ∀ ⦃S : KFieldM⦄ ⦃p⦄, KSourceM w S → KY hZ p S → KSourceV w (divDen g S)

namespace Restore

/-- Restoration channel. -/
structure Port where
  W : Hy (Set (V 4))
  loss : ℝ
  gd : KFieldM
  I : Transport.KOp
  A : KFieldM
  gain : ℝ

namespace Port

def channel (t : Port) (q : ℝ) : Channel := ⟨hull t.W, q + t.gain⟩

/-- Old metric g₀. Target price increase `gain`, at least 0.3h; feedback
loss f, channel transport loss `loss`; and an initial change at q (large).
Width w. -/
structure Good (t : Port) (g₀ : KFieldM) (w q f : ℝ) : Prop where
  budget : 0.3 * hVal + f + t.loss ≤ q
  rate : 0.3 * hVal ≤ t.gain
  works : Transport.KWorks hZ t.loss w t.W t.gd t.I
  nominal : Admits w t.gd
  cover : Track (0.3 * hVal + t.loss) t.gd g₀
  src : KSourceM w t.A
  support : Function.support t.A ⊆ hull t.W
  size : KY hZ (t.gain + f + t.loss) t.A
  coverLeak : Function.support (divDen g₀ t.A) ⊆ hull t.W
  leak : KY hZ (q + t.gain + t.loss) (divDen g₀ t.A)

/-- Quality of a metric being fed back. -/
structure Quality (g₀ : KFieldM) (w q f : ℝ) (g : KFieldM) : Prop where
  regular : Admits w g
  delta : Track (q - f) g₀ g

/-- Correction update, as a function of one correction B and metric g. -/
def force (t : Port) (g B : KFieldM) : KFieldV :=
  (divDen t.gd B - divDen g B) - divDen g t.A

def push (t : Port) (g B : KFieldM) : KFieldM :=
  t.I (t.force g B)

variable {t : Port} {g₀ : KFieldM} {w q f : ℝ}

/-- Pushing according to an actual metric g. -/
structure Played (t : Port) (g₀ : KFieldM) (w q f : ℝ) (g B : KFieldM) : Prop
    extends t.Good g₀ w q f, Quality g₀ w q f g where
  ok : (t.channel q).OK w B

namespace Played
variable {g B : KFieldM} (h : t.Played g₀ w q f g B)
include h

lemma ky : KY hZ (q + t.gain) B :=
  h.ok.ky

lemma track : Track (0.3 * hVal + t.loss) t.gd g :=
  h.cover.trans (h.delta.mono (by linarith only [h.budget]))

lemma src_force : KSourceV w (t.force g B) :=
  ((h.nominal h.ok.src h.ky).sub (h.regular h.ok.src h.ky)).sub
    (h.regular h.src h.size)

lemma support_force : Function.support (t.force g B) ⊆ hull t.W := by
  refine (Function.support_sub _ _).trans (Set.union_subset
    ((support_div_pair ..).trans h.ok.zone) ?_)
  rw [← sub_add_cancel (divDen g t.A) (divDen g₀ t.A)]
  exact (Function.support_add _ _).trans (Set.union_subset
    ((support_div_pair ..).trans h.support) h.coverLeak)

lemma ky_force : KY hZ (q + t.gain + t.loss) (t.force g B) := by
  refine (y_mono (h.track.div h.ky) (by linarith only [hVal_pos])).sub ?_
  rw [← sub_add_cancel (divDen g t.A) (divDen g₀ t.A)]
  exact (y_mono (h.delta.symm.div h.size) (by linarith only)).add h.leak

/-- Push preserves the pool. -/
lemma push_ok : (t.channel q).OK w (t.push g B) :=
  let hw := h.works.solves h.src_force h.support_force
  ⟨hw.1, hw.2.1,
    y_mono (h.works.bound h.src_force h.support_force h.ky_force)
      (add_sub_cancel_right (q + t.gain) _).ge⟩

variable [Cal.ZoomTheory]

/-- Exact conservation at fixed point. -/
lemma conserved (e : t.push g B = B) : divDen g (t.A + B) = 0 := by
  have hd : divDen t.gd B = t.force g B :=
    calc
      _ = divDen t.gd (t.push g B) := congrArg _ e.symm
      _ = _ := (h.works.solves h.src_force h.support_force).2.2
  unfold force at hd
  rw [sub_right_comm, sub_sub, eq_sub_iff_add_eq, add_eq_left] at hd
  rwa [div_add g h.src h.ok.src]

/-- Push contracts. -/
lemma push_lip {g' B'} (h' : t.Played g₀ w q f g' B') {p : ℝ}
    (tclose : Track (p - f) g g') (d : KY hZ p (B - B')) :
    KY hZ (p + 0.3 * hVal) (t.push g B - t.push g' B') := by
  unfold push
  rw [← map_sub]
  refine y_mono (h.works.bound (h.src_force.sub h'.src_force)
    ((Function.support_sub _ _).trans (Set.union_subset h.support_force h'.support_force)) ?_)
    (add_sub_cancel_right _ _).ge
  have e : t.force g B - t.force g' B' =
      ((divDen t.gd (B - B') - divDen g (B - B')) -
        (divDen g B' - divDen g' B')) - (divDen g t.A - divDen g' t.A) := by
    rw [div_sub t.gd h.ok.src h'.ok.src, div_sub g h.ok.src h'.ok.src]
    unfold force
    abel
  rw [e]
  exact ((y_mono (h.track.div d) (by linarith only)).sub
    (y_mono (tclose.div h'.ky) (by linarith only [h.budget, h.rate, hVal_pos]))).sub
      (y_mono (tclose.div h.size) (by linarith only [h.rate]))

end Played
end Port

variable [AxK.Theory] [Cal.ZoomTheory] [ArcTheory]
variable {ι : Type} {g₀ : KFieldM} {w q f : ℝ}

abbrev pool (t : ι → Port) (w q : ℝ) :=
  Bridge.pool w (fun i => (t i).channel q)

/-- Simultaneous correction. -/
theorem restore (t : ι → Port) (hq : 0 ≤ q) (ht : ∀ i, (t i).Good g₀ w q f)
    (g : (ι → KFieldM) → KFieldM)
    (hg : ∀ B ∈ pool t w q, Port.Quality g₀ w q f (g B))
    (hl : ∀ X ∈ pool t w q, ∀ Y ∈ pool t w q, ∀ p,
      (∀ i, KY hZ p (X i - Y i)) → Track (p - f) (g X) (g Y)) :
    ∃ B ∈ pool t w q, ∀ i, divDen (g B) ((t i).A + B i) = 0 := by
  let c i := (t i).channel q
  have hc (i) : 0 ≤ (c i).price :=
    add_nonneg hq (by linarith only [(ht i).rate, hVal_pos])
  have play {B} (hb : B ∈ pool t w q) (i : ι) :
      (t i).Played g₀ w q f (g B) (B i) :=
    ⟨ht i, hg B hb, hb i⟩
  obtain ⟨B, hb, e⟩ := fix_pool (w := w) hc (fun B i => (t i).push (g B) (B i))
    ⟨0, zero_pool .zero⟩
    (fun _ hb i => (play hb i).push_ok)
    (fun _ hx _ hy _ h i => (play hx i).push_lip (play hy i) (hl _ hx _ hy _ h) (h i))
  exact ⟨B, hb, fun i => (play hb i).conserved (congrFun e i)⟩

end Restore

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
