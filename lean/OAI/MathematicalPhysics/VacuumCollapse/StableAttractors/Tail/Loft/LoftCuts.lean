module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Loft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymClosure
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Gain.Gain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Gain.GainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawEquations -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawSplice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeCKExt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Punct -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Tracks -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailFlat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice

-- internal

/-!
# Cut geometry for interior spatial gain

Inside the wedge the crude scale is the depth in the active band
(including the lower graph) and one elsewhere. Cutting along a
comoving depth gives outflow domains on which this scale is bounded
below on slice interiors. Conversely each interior point lies in a
cut interior at comparable cost. We translate gain on these cuts to
an estimate at all interior points, then regularity through the boundary away
from the axis. The core extension has good bounds everywhere.

Public API for basic geometry of a good `Loft` (a wedge upgrade problem).
The cut arguments internal to this file are for `LoftAPI`:
see `Prepared.linear` and `Prepared.nonlinear` tying them together
to give generic applications of spatial gain on a system of cuts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false
open scoped Accelerate
noncomputable section

open scoped Dominance Source.Config

open Wedge Cyl ER Set Aug Filter Topology

variable {c : Source.Config}

variable {B : Loft c} {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {R : ℋ ℝ} {x : ℋ (X 4)}

-- begin internal

/-! ## Aligned wedge cuts -/

section Aligned

open Wedge.Drum

variable {D : Drum} (h : D.Sound) {p : X 4}
include h

theorem depthMem (hp : p ∈ D.punct) : depthBad D p ∈ Ioc 0 1 := by
  by_cases hm : p ∈ D.strip
  · rw [depthBand hm]
    exact Ioo_subset_Ioc_self (h.strip_ρ hm hp)
  · rw [depthOff hm]; exact ⟨one_pos, le_rfl⟩

/-- A weak form of lower semicontinuity. -/
theorem depthNear (hp : p ∈ D.punct) :
    ∀ᶠ q in 𝓝 p, depthBad D p / 2 ≤ depthBad D q := by
  by_cases hm : p ∈ D.strip
  · have hd := depthMem h hp
    filter_upwards [h.ρ_reg.continuous.continuousAt.eventually
      (le_mem_nhds ((half_lt_self hd.1).trans_eq (depthBand hm)))] with q hq
    by_cases hx : q ∈ D.strip
    · rwa [depthBand hx]
    · rw [depthOff hx]; exact (half_lt_self hd.1).le.trans hd.2
  · filter_upwards [h.isClosed_strip.isOpen_compl.mem_nhds hm] with q hq
    rw [depthOff hm, depthOff hq]
    norm_num

variable {a : ℝ}

theorem depthCut (hp : p ∈ interior (D.cut a)) (ht : depth D.b a (p 0) ≤ D.tail) :
    depth D.b a (p 0) ≤ depthBad D p := by
  by_cases hm : p ∈ D.strip
  · rw [depthBand hm]
    rw [← h.moving_eq ht]
    exact (h.strip_dipped (D.moving a) hp (h.moving_mem ..).1 hm).le
  · rw [depthOff hm]
    exact ht.trans h.tail_lt_one.le

/-- The interior is covered at the right prices: we dial an exact
(non-optimal) depth so the point is strictly on the good side of a cut. -/
theorem coverCut (hp : p ∈ interior D.wedge) :
    ∃ a, p ∈ interior (D.cut a) ∧ depth D.b a (p 0) ≤ D.tail ∧
      depth D.b a (p 0) = depthBad D p * D.tail / 8 := by
  have hh := h.interior_punct_wedge hp
  obtain ⟨hz, ho⟩ := depthMem h hh
  let r := depthBad D p * D.tail / 8
  let a := p 0 - Real.log r / D.b.κ
  have he : depth D.b a (p 0) = r := by
    unfold depth a
    rw [sub_sub_cancel, mul_div_cancel₀ _ h.κ_pos.ne']
    exact Real.exp_log (div_pos (mul_pos hz h.tail_pos) (by norm_num))
  let g := fun q : X 4 => 2 * depth D.b a (q 0)
  have ht : g p < D.tail := by
    unfold g; rw [he]; unfold r
    linarith only [mul_le_of_le_one_left h.tail_pos.le ho, h.tail_pos]
  have hs : g p < depthBad D p / 2 := by
    unfold g; rw [he]; unfold r
    linarith only [mul_le_of_le_one_right hz.le h.tail_lt_one.le, hz]
  have small {q} (t : g q < D.tail) : depth D.b a (q 0) ≤ D.tail := by
    unfold g at t; linarith only [t, h.tail_pos]
  refine ⟨a, mem_interior_iff_mem_nhds.mpr ?_, small ht, he⟩
  have lim : ContinuousAt g p := (show Continuous g by unfold g depth; fun_prop).continuousAt
  filter_upwards [mem_interior_iff_mem_nhds.mp hp, depthNear h hh,
    lim.eventually (gt_mem_nhds ht), lim.eventually (gt_mem_nhds hs)] with q hq hd t s
  by_contra hn
  have hw := (h.wedge_diff_cut hq hn).1
  rw [h.moving_eq (small t)] at hw
  rw [depthBand (D.band_mono t.le hw)] at hd
  exact (s.trans_le hd).not_ge hw.1

end Aligned

/-! ## Lab interior and costs -/

def Inside (B : Loft c) (I : ℋ (Set ℝ)) (x : ℋ (X 4)) : Prop :=
  Ev (x ∈ interior B.p.domain ∧ x 0 ∈ I)

def cost (B : Loft c) (R : ℋ ℝ) (x : ℋ (X 4)) : ℋ ℝ :=
  R / B.bad (B.p.psi x)

lemma Inside.time (hx : B.Inside I x) : Ev (x 0 ∈ I) := hx.mono fun h => h.2
lemma Inside.domain (hx : B.Inside I x) : Ev (x ∈ B.p.domain) :=
  hx.mono fun h => interior_subset h.1
lemma Inside.lab (hx : B.Inside I x) : Ev (x ∈ B.p.lab I) :=
  hx.mono fun h => (Play.Charts.lab _).mpr ⟨interior_subset h.1, h.2⟩
lemma Inside.univ (hx : B.Inside I x) : B.Inside Set.univ x := hx.mono fun h => ⟨h.1, trivial⟩

lemma horizontal {s : Set (X 4)} {δ : ℝ} (hs : HCones s δ) (hd : 0 < δ)
    {x} (hx : x ∈ s) : x ∈ closure {y ∈ interior s | y 0 = x 0} := by
  have ht : X.tail x ∈ closure (X.cons (x 0) ⁻¹' interior s) := by
    rw [← hs.interior_slice hd, (hs.lip_slice hd _).closure_interior]
    exact subset_closure (by rwa [mem_preimage, X.cons_tail])
  have hm : MapsTo (X.cons (x 0)) (X.cons (x 0) ⁻¹' interior s)
      {y ∈ interior s | y 0 = x 0} := fun y hy => ⟨hy, X.cons_zero ..⟩
  simpa only [X.cons_tail] using hm.closure (by fun_prop) ht

-- end internal

/-! ### Geometry API -/

namespace Good

variable (h : B.Good)
include h

public theorem sound : Ev B.D.Sound := /-impl-/ h.tidy.sound

public theorem solved : Ev B.p.Solves := /-impl-/ h.solves.mono fun h => h.1

public theorem charts : Ev (B.p.Charts (mid c)) := /-impl-/ h.solved.mono fun h => h.charts

public theorem wedge : Ev (B.p.D = B.D.wedge) := /-impl-/ h.exact.mono fun h => h.1

public theorem base : Ev (B.D.b = B.b) := /-impl-/ h.exact.mono fun h => h.2.1

public theorem period : Ev (B.p.L = B.s.L) := /-impl-/ h.exact.mono fun h => h.2.2.1

public theorem par : Ev (B.p.par = B.s.orbit.par) := /-impl-/ h.exact.mono fun h => h.2.2.2.2

public theorem valid : Ev B.p.Valid := /-impl-/ by
  obtain ⟨_, hd⟩ := h.tidy.sturdy
  evt [h.wedge, h.period, h.periodic, hd] with w e p d
  exact d.valid w (e.symm ▸ h.station.pos) p

public theorem domain_tube : Ev (B.p.domain ⊆ tube 1) := /-impl-/ by
  evt [h.charts, h.valid] with c v
  exact c.domain_subset v

public theorem tube_mem (hx : Ev (x ∈ B.p.domain)) : Ev (x ∈ tube 1) := /-impl-/ by
  evt [h.domain_tube, hx] with s hx
  exact s hx

public theorem pos : 0 < B.b.κ := /-impl-/ h.station.geo.rates.pos

public theorem unit_envelope : Envelope B.G B.b.κ I 1 := /-impl-/ Envelope.one _ h.pos.le _

public theorem open_closed {y : ℋ (X 4)} (hy : B.Open I y) : B.Closed I y := /-impl-/ by
  unfold Open at hy; unfold Closed
  evt [hy, h.sound] with hy d
  exact ⟨hy.1, interior_subset hy.2, d.interior_punct_wedge hy.2⟩

public theorem bad_mem {y : ℋ (X 4)} (hy : B.Closed I y) : Ev (B.bad y ∈ Ioc 0 1) := /-impl-/ by
  unfold Closed at hy
  evt [hy, h.sound] with hy d
  exact depthMem d hy.2.2

variable {y : ℋ (X 4)}

public theorem lab_mem (hy : B.Closed I y) : Ev (B.p.phi y ∈ B.p.lab I) := /-impl-/ by
  evt [h.wedge, hy] with e hy
  exact ⟨_, ⟨e.symm ▸ hy.2.1, hy.1⟩, rfl⟩

public theorem domain (hy : B.Closed I y) : Ev (B.p.phi y ∈ B.p.domain) := /-impl-/
  (h.lab_mem hy).mono (fun h => ((Play.Charts.lab _).mp h).1)

public theorem core_domain : Ev (B.core ⊆ B.p.domain) := /-impl-/ by
  evt [h.wedge, h.sound] with w d
  exact image_mono (w.symm ▸ d.core_subset_wedge)

public theorem interior_iff :
    Ev (∀ y, B.p.phi y ∈ interior B.p.domain ↔ y ∈ interior B.D.wedge) := /-impl-/ by
  evt [h.wedge, h.charts] with e g
  intro y
  rw [← e, Play.domain, DataJet.phi_interior g, g.psi_phi]

-- begin internal

theorem unit : B.Prices univ 1 1 :=
  ⟨Ev.all Past.univ, Ev.all le_rfl, h.unit_envelope⟩

theorem align (hx : B.Inside I x) : B.Open I (B.p.psi x) := by
  unfold Inside at hx; unfold Open
  evt [hx, h.charts, h.wedge] with hx c w
  rw [Play.psi_time, ← w]
  exact ⟨hx.2, (DataJet.phi_interior c _ _).mp hx.1⟩

theorem badInside (hx : B.Inside I x) : Ev (B.bad (B.p.psi x) ∈ Ioc 0 1) :=
  h.bad_mem (I := I) (y := B.p.psi x) (h.open_closed (h.align hx))

theorem large (hp : B.Prices I R w) (hx : B.Inside I x) : Ev (1 ≤ B.cost R x) := by
  evt [hp.R, h.badInside hx] with p b
  exact (one_le_div b.1).mpr (b.2.trans p)

open HFMax

/-- Uniform horizontal cones, closedness and cylinder bounds.
Use one family for all three types of domain. -/
def Region (z : ℋ (Set (X 4))) : Prop :=
  Ev (Domain z) ∧ ∃ δ > 0, Ev (HCones z δ)

theorem region {s : ℋ (Set (X 4))} (hs : Ev (B.D.DrumSet s)) : Region (B.p.phi '' s) := by
  obtain ⟨δ, hδ, hi⟩ := h.inward
  have cones : Ev (HCones (B.p.phi '' s) δ) := by
    evt [hi, hs]
    exact hi.hCones hs
  refine ⟨?_, δ, hδ, cones⟩
  evt [hs, h.sound, h.charts, cones] with hs d c cone
  exact ⟨c.homeo.isClosedMap _ (d.closed hs),
    image_subset_iff.mpr (fun _ hp => (c.phi_tube (by norm_num)).mpr (hs.subset_full hp).1),
    δ, hδ, cone⟩

theorem regionCore : Region B.core := h.region (h.sound.mono (·.drumSet_core))
theorem regionDomain : Region B.p.domain := h.region (by evt [h.wedge] with w; rw [w]; exact .wedge)

omit h in
theorem Region.repair {G : Gauge} {s : ℋ (Set (X 4))} (hs : Region s) : GoodRepair G s :=
  .of_cones (hs.1.mono (·.closed)) hs.2

-- end internal

public theorem repair_domain : GoodRepair B.G B.p.domain := /-impl-/
  h.regionDomain.repair

public theorem repair_core : GoodRepair B.G B.core := /-impl-/
  h.regionCore.repair

/-- Approach through the interior at the same time, paying
at most twice the crude price of the closed test point. -/
public theorem horizontal_open (hy : B.Closed I y) :
    Ev (y ∈ closure {x | x ∈ interior B.D.wedge ∧ x 0 = y 0 ∧
      B.bad y / 2 ≤ B.bad x}) := /-impl-/ by
  obtain ⟨_, hs⟩ := h.tidy.sturdy
  evt [hy, hs] with hy hs
  have horiz := horizontal (hs.hCones .wedge) hs.pos hy.2.1
  have near := depthNear hs.toSound hy.2.2
  exact mem_closure_iff_frequently.mpr (((mem_closure_iff_frequently.mp horiz).and_eventually
    near).mono (fun _ h => ⟨h.1.1, h.1.2, h.2⟩))

end Good

-- begin internal

/-! ## Gain on cuts -/

/-- Parameters for one comoving cut: depth 1 at time `a`, past of
the end time `e`. -/
structure Cut where
  a : ℋ ℝ
  e : ℋ ℝ

namespace Cut

def d (q : Cut) (B : Loft c) : ℋ (ℝ → ℝ) := depth B.D.b q.a
def zone (q : Cut) (B : Loft c) : ℋ (Set (X 4)) := B.p.phi '' B.D.cut q.a
def J (q : Cut) : ℋ (Set ℝ) := Iic q.e
def price (q : Cut) (B : Loft c) (R : ℋ ℝ) : ℋ (ℝ → ℝ) := fun t => R / q.d B t

open HFMax

structure Valid (q : Cut) (B : Loft c) (I : ℋ (Set ℝ)) : Prop where
  good : B.Good
  time : Ev (q.J ⊆ I)
  end_depth : Ev (q.d B q.e ≤ B.D.tail)

namespace Valid
variable {q : Cut} (h : q.Valid B I)
include h

theorem region : Good.Region (q.zone B) := h.good.region (Ev.all (B.D.drumSet_cut _))

theorem sub : Ev (q.zone B ⊆ B.p.domain) := by
  evt [h.good.sound, h.good.wedge] with d e
  change _ ⊆ B.p.phi '' B.p.D
  rw [e]
  exact image_mono (d.cut_subset_wedge _)

theorem tail : Ev (∀ t ∈ q.J, q.d B t ≤ B.D.tail) := by
  evt [h.end_depth, h.good.sound] with e D
  exact fun _ ht => le_trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (show _ ≤ _ from ht) _) D.κ_pos.le))) e

theorem size (hw : Envelope B.G B.b.κ I w) : Envelope B.G B.b.κ q.J w where
  nonneg := by
    evt [h.time, hw.nonneg] with t s
    exact fun _ hx => s _ (t hx)
  past he := hw.past (by evt [he, h.time] with e s; exact ⟨e.1, s e.2⟩)

theorem cost_large (hr : Ev (1 ≤ R)) : Ev (∀ t ∈ q.J, 1 ≤ q.price B R t) := by
  evt [h.tail, hr, h.good.sound] with d r D
  exact fun _ ht => (one_le_div (depth_pos ..)).mpr ((d _ ht).trans (D.tail_lt_one.le.trans r))

theorem cost (hr : Ev (1 ≤ R)) : Envelope B.G B.b.κ q.J (q.price B R) where
  nonneg := (h.cost_large hr).mono fun d t ht => zero_le_one.trans (d t ht)
  past {s t} _ := by
    apply Gauge.Dom.refl.congr_right
    evt [h.good.base] with e
    rw [← e]
    change R / depth B.D.b q.a s = (R / depth B.D.b q.a t) * depth B.D.b s t
    rw [← depth_div _ q.a t s]
    field_simp [depth_ne]

theorem barrier (mid_ok : 1 ≤ (mid c : ℕ∞)) : Ev (∀ y ∈ frontier (q.zone B), y 0 ∈ q.J →
    HFMax.Barrier (q.zone B) (B.p.tensor y) y) := by
  evt [h.tail, h.good.sound, h.good.charts, h.good.guards] with t d c g
  intro y hy ht
  apply barrier_chart hy ((c.lower mid_ok).pose_reg _) (c.pose_valid _)
  intro p hp e
  exact Drum.Guards.barrier_cut d (e.symm ▸ t _ ht) (g.mono (d.cut_subset_wedge _)) hp

/-- A spatial gain test only sees domain-interior points, with crude
price controlled by the price indexed by the cut. -/
theorem see {t : ℋ ℝ} {z : ℋ (X 3)} (ht : Ev (t ∈ q.J))
    (hz : Ev (z ∈ interior (HFMax.cross (q.zone B) t))) :
    B.Inside I (X.cons t z) ∧
      ∀ R, B.G.Dom (B.cost R (X.cons t z)) (q.price B R t) := by
  have hx : Ev (X.cons t z ∈ interior (q.zone B)) := by
    obtain ⟨δ, hδ, hc⟩ := h.region.2
    evt [hc, hz]
    exact Set.ext_iff.mp (hc.interior_slice hδ t) z |>.mp hz
  constructor
  · unfold Inside
    evt [hx, ht, h.sub, h.time] with hx ht s e
    exact ⟨interior_mono s hx, by rw [X.cons_zero]; exact e ht⟩
  · intro R
    have le : Ev (q.d B t ≤ B.bad (B.p.psi (X.cons t z))) := by
      evt [hx, ht, h.good.charts, h.good.sound, h.tail] with hx ht c d p
      have hm := (DataJet.phi_interior c (B.D.cut q.a) _).mp hx
      have l := depthCut d hm
      rw [Play.psi_time, X.cons_zero] at l
      exact l (p _ ht)
    have pos : Ev (0 < q.d B t) := Ev.all (depth_pos ..)
    unfold Loft.cost price
    dominance only [le, pos]

end Valid
end Cut

open HFMax

/-- Conversely we can test gain bounds at any domain-interior point,
at a cost within the gauge: the ratio is at most `8 / tail`. -/
theorem Good.cover (h : B.Good) (hp : Ev (Past I)) (hx : B.Inside I x) :
    ∃ q : Cut, q.Valid B I ∧ Ev (x 0 ∈ q.J) ∧
      Ev (X.tail x ∈ interior (HFMax.cross (q.zone B) (x 0))) ∧
      ∀ R, B.G.Dom (q.price B R (x 0)) (B.cost R x) := by
  have hy := h.align hx
  unfold Open at hy
  have hoff : Ev (∃ a, B.p.psi x ∈ interior (B.D.cut a) ∧
      depth B.D.b a (x 0) ≤ B.D.tail ∧
      depth B.D.b a (x 0) = B.bad (B.p.psi x) * B.D.tail / 8) := by
    evt [hy, h.sound] with hy d
    have hv := coverCut d hy.2
    rw [Play.psi_time] at hv
    exact hv
  obtain ⟨a, ha⟩ := Ev.exists_iff.mp hoff
  refine ⟨⟨a, x 0⟩, ⟨h, ?_, ha.mono (·.2.1)⟩, Ev.all (mem_Iic.mpr le_rfl), ?_, ?_⟩
  · evt [hx.time, hp] with t p
    exact fun _ hs => p.lower hs t
  · evt [ha, h.charts] with ha c
    apply preimage_interior_subset_interior_preimage (by fun_prop)
    rw [mem_preimage, X.cons_tail]
    exact (DataJet.phi_interior c (B.D.cut a) x).mpr ha.1
  · intro R
    change B.G.Dom (R / depth B.D.b a (x 0)) _
    unfold cost
    dominance only [ha.mono (·.2.2), h.tidy.tail]

/-! ## Transfer between cuts and whole wedge -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All spatial derivative bounds of the data pair, point by point. -/
def Space (B : Loft c) (I : ℋ (Set ℝ)) (R : ℋ ℝ) (w : ℋ (ℝ → ℝ))
    (u : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), B.Inside I x →
    DataJet.Spatial B.G ⊤ u x (B.cost R x) (w (x 0))

/-- All spacetime bounds in the interior. -/
def Crude (B : Loft c) (I : ℋ (Set ℝ)) (R : ℋ ℝ) (w : ℋ (ℝ → ℝ))
    (u : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), B.Inside I x →
    B.G.Sym ⊤ u x (fun _ => B.cost R x) (w (x 0))

variable {u : ℋ (X 4 → E)}

theorem Good.space (h : B.Good) (hp : Ev (Past I))
    (gain : ∀ q : Cut, q.Valid B I →
      Gain.Bounds B.G (q.zone B) q.J ⊤ (DataJet.pair u) (q.price B R) w) :
    B.Space I R w u := by
  intro x hx
  obtain ⟨q, hq, ht, hx, le⟩ := h.cover hp hx
  exact (gain q hq _ ht _ hx).cost_iso (le R)

/-- Through boundaries away from axis, both the magnitude envelope
and crude price are locally bounded (allowing a larger magnitude
from slightly later in time). -/
theorem Good.local_costs (h : B.Good) (hp : B.Prices I R w)
    (ht : Ev (x 0 ∈ I)) (hx : Ev (B.p.psi x ∈ B.D.punct)) :
    ∃ U : ℋ (Set (X 4)), Ev (IsOpen U) ∧ Ev (x ∈ U) ∧ Ev (∀ y ∈ U, y 0 ∈ I) ∧
    ∃ a : ℋ ℝ, ∀ y : ℋ (X 4), Ev (y ∈ U) →
      B.G.Dom (w (y 0)) a ∧ B.G.Dom (B.cost R y) (B.cost R x) := by
  have ex : Ev (∃ t ∈ I, x 0 < t ∧ t < x 0 + 1) := by
    evt [hp.past, ht] with p ht
    exact nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (p.open_set.mem_nhds ht))
      (Ioo_mem_nhdsGT (lt_add_one _)))
  obtain ⟨t, et⟩ := Ev.exists_iff.mp ex
  let U : ℋ (Set (X 4)) := interior {y | y 0 ∈ I ∧ t - y 0 ∈ Icc 0 1 ∧
      B.bad (B.p.psi x) / 2 ≤ B.bad (B.p.psi y)}
  refine ⟨U, Ev.all isOpen_interior, ?_, Ev.all (fun y hy => (interior_subset hy).1), w t, ?_⟩
  · evt [et, hp.past, ht, h.charts, h.sound, hx] with e p ht c d hx
    have hu : ContinuousAt (fun y : X 4 => y 0) x := (continuous_apply _).continuousAt
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (hu (p.open_set.mem_nhds ht))
      (inter_mem ((continuousAt_const.sub hu) (Icc_mem_nhds (sub_pos.mpr e.2.1)
          (show t - x 0 < 1 by linarith only [e.2.2])))
        ((c.psi_reg x).continuousAt (depthNear d hx))))
  · intro y hy
    refine ⟨hp.envelope.short t _ (et.mono (·.1)) (A := 1)
      (hy.mono fun hy => (interior_subset hy).2.1), ?_⟩
    have q := hy.mono fun hy => (interior_subset hy).2.2
    have bx : Ev (0 < B.bad (B.p.psi x)) :=
      (hx.and h.sound).mono fun m => (depthMem m.2 m.1).1
    unfold cost
    dominance only [q, bx]

/-- Thus pointwise spatial estimates include local control as needed
to recover time regularity from the equation. -/
theorem Space.local_est (hs : B.Space I R w u)
    (h : B.Good) (hp : B.Prices I R w) (hx : B.Inside I x) :
    DataJet.Locally B.G ⊤ u x := by
  obtain ⟨U, o, m, t, a, b⟩ := h.local_costs hp hx.time
    ((h.open_closed (h.align hx)).mono fun h => h.2.2)
  refine ⟨U ∩ interior B.p.domain, ?_, B.cost R x, a, ?_⟩
  · unfold Inside at hx
    evt [o, m, hx]
    exact (o.inter isOpen_interior).mem_nhds ⟨m, hx.1⟩
  · intro y hy
    have ht : B.Inside I y := by unfold Inside; evt [t, hy]; exact ⟨hy.2, t _ hy.1⟩
    obtain ⟨p, q⟩ := b y (hy.mono (·.1))
    have s := hs y ht
    unfold DataJet.Spatial at s
    exact (s.mono p).cost_iso q

/-! ## Through boundary and core extension -/

def ContinuousLab (B : Loft c) (I : ℋ (Set ℝ)) (u : ℋ (X 4 → E)) : Prop :=
  Ev (ContinuousOn u {x | x ∈ B.p.domain ∧ x 0 ∈ I})

variable [CompleteSpace E]

namespace Crude
variable (s : B.Crude I R w u) (h : B.Good) (hp : B.Prices I R w)
    (hc : B.ContinuousLab I u)
include s h hp hc

theorem core (ht : Ev (x 0 ∈ I)) :
    B.G.Sym ⊤ (B.rep u) x (fun _ => R) (w (x 0)) := by
  refine sym_extend_past h.repair_core (.of_le ?_) hp.past
    hp.envelope.short ?_ ?_ x ht
  · evt [hp.R] with r
    simpa using r.trans (le_abs_self _)
  · unfold ContinuousLab at hc
    evt [hc, h.core_domain] with hc t
    exact hc.mono fun y hy => ⟨t hy.1, hy.2⟩
  · intro y hy
    have hx : B.Inside I y := by
      unfold Inside
      evt [hy, h.core_domain] with hy t
      exact ⟨interior_mono t hy.1, hy.2⟩
    have eq : Ev (B.cost R y = R) := by
      evt [hy, h.charts, h.sound] with hy c d
      have e : B.bad (B.p.psi y) = 1 :=
        depthOff (d.interior_core_not_strip ((DataJet.phi_interior c _ _).mp hy.1))
      exact (show R / B.bad (B.p.psi y) = R by rw [e, div_one])
    exact ((s y hx).lower le_top).cost_iso (Gauge.Dom.refl.congr_right eq)

/-- Regularity through Lipschitz boundaries, away from the axis. -/
theorem edge (ht : Ev (x 0 ∈ I)) (hz : Ev (B.p.psi x ∈ B.D.punct)) :
    UCAt ⊤ (B.ext u) x := by
  obtain ⟨U, o, m, t, a, b⟩ := h.local_costs hp ht hz
  obtain ⟨d, hd, hcon⟩ := h.regionDomain.2
  have hr := h.repair_domain.1
  have int (y : ℋ (X 4)) (hy : Ev (y ∈ interior B.p.domain ∩ U)) :
      B.G.Sym (⊤+1) u y (fun _ => B.cost R x) a := by
    have ht : B.Inside I y := by
      unfold Inside; evt [hy, t]; exact ⟨hy.1, t _ hy.2⟩
    obtain ⟨p, q⟩ := b y (hy.mono (·.2))
    exact (((s y ht).cost_iso q).mono p).lower le_top
  unfold ContinuousLab at hc
  intro n hn
  have cu : Ev (ContinuousOn u (closure B.p.domain ∩ U)) := by
    evt [hr, hc, t]
    rw [hr.1.closure_eq]
    exact hc.mono fun _ hy => ⟨hy.1, t _ hy.2⟩
  have ck := Gauge.uckAt_of_sym (hcon.mono fun c => c.lip hd) o m cu int n hn
  evt [ck, hr, hc, ht, hp.past] with ck hr hc ht p
  exact hr.extend_ck (fun _ => ck) (hc.mono fun y hy =>
    ⟨interior_subset hy.1, p.lower (read_past hy) ht⟩)

theorem warm : B.Warm I R w u where
  rep _ := s.core h hp hc
  crude y hy := by
    have hx : B.Inside I (B.p.phi y) := by
      unfold Inside
      evt [hy, h.interior_iff] with hy e
      rw [e, Play.phi_time]
      exact hy.symm
    have eq : Ev (B.cost R (B.p.phi y) = R / B.bad y) := by
      evt [h.charts] with c
      unfold cost; rw [c.psi_phi]
    exact (s _ hx).cost_iso (Gauge.Dom.refl.congr_right eq)
  smooth y hy := by
    unfold Closed at hy
    refine s.edge h hp hc (hy.mono (·.1)) ?_
    evt [hy, h.charts] with hy c
    rw [c.psi_phi]; exact hy.2.2

end Crude

/-! ## Applying the abstract gain theorem -/

open Wave

def Low (B : Loft c) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ))
    (n : ℕ) (u : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), B.Inside I x → B.G.Sym n u x 1 (w (x 0))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Shared coefficient/domain assumptions. `k` is the gain level and `n`
its lower regularity count. -/
structure Rated (B : Loft c) (k n : ℕ) (A : ℋ (LinearEq ι)) : Prop where
  large : 2000 ≤ k
  range : 2*k ≤ 3*n ∧ n ≤ k
  principal : Ev (∀ y, (A y).p = ER.wp (B.p.g y))
  reference : ∃ L : LinearEq ι, (∀ y, (L y).p = ER.wp (B.s.orbit.g y)) ∧
    Tracks B.p.domain A L ∧
    ∀ j : ℕ, k + 50 ≤ j → UpperRate L j ((k + 10 - (j:ℝ)) * B.b.κ)

/-- Shared solution assumptions. The split term `T` here
is lab-frame, so in the linearized case it incorporates chart motion. -/
structure Prepared (B : Loft c) (I : ℋ (Set ℝ)) (R : ℋ ℝ)
    (w : ℋ (ℝ → ℝ)) (k n : ℕ) (A : ℋ (LinearEq ι)) (g f : ℋ (HFMax.Field ι)) : Prop where
  good : B.Good
  prices : B.Prices I R w
  rated : B.Rated k n A
  smooth (x : ℋ (X 4)) : Ev (x ∈ B.p.lab I) → Ev (CAt 10 g x)
  source : B.Crude I R w f
  split : ∃ T : ℋ (HFMax.Field ι), ∀ x : ℋ (X 4), B.Inside I x →
    DataJet.First B.G n T x 1 (w (x 0)) ∧
    DataJet.First B.G ⊤ T x (B.cost R x) (w (x 0)) ∧
    DataJet.First B.G (k+100) (g - T) x 1 (w (x 0))

variable {q : Cut} {K n : ℕ}

omit [CompleteSpace E]
variable {v : ℋ (ℝ → ℝ)}

theorem Crude.bounds (hb : B.Crude I R v u) (hq : q.Valid B I) :
    Gain.Bounds B.G (q.zone B) q.J ⊤ (slice u) (q.price B R) v := by
  intro t ht z hz
  obtain ⟨hx, p⟩ := hq.see ht hz
  have h := DataJet.slice_sym ((hb _ hx).cost_iso (p R))
  simpa only [DataJet.Slice, X.cons_zero, X.tail_cons] using! h

theorem Low.bounds (hb : B.Low I v n u) (hq : q.Valid B I) :
    Gain.Bounds B.G (q.zone B) q.J n (slice u) 1 v := by
  intro t ht z hz
  have h := DataJet.slice_sym (hb _ (hq.see ht hz).1)
  simpa only [DataJet.Slice, X.cons_zero, X.tail_cons] using! h

/-- Transfer an interior pointwise equation to a cut. -/
lemma Cut.Valid.all (hq : q.Valid B I)
    {P : ℋ (X 4 → Prop)} (he : ∀ x : ℋ (X 4), B.Inside I x → Ev (P x)) :
    Ev (∀ x ∈ interior (q.zone B), x 0 ∈ q.J → P x) := by
  refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun ht => he x ?_
  unfold Inside
  evt [hx, ht, hq.sub, hq.time] with hx ht z t
  exact ⟨interior_mono z hx, t ht⟩

/-- Pointwise equations hold as germs. -/
lemma germ {P : ℋ (X 4 → Prop)}
    (hp : Ev (Past I))
    (he : ∀ x : ℋ (X 4), B.Inside I x → Ev (P x)) (hx : B.Inside I x) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  have hall : Ev (∀ x, x ∈ interior B.p.domain ∧ x 0 ∈ I → P x) :=
    Ev.forall_imp.mpr he
  unfold Inside at hx
  evt [hall, hx, hp] with e hx p
  filter_upwards [isOpen_interior.mem_nhds hx.1,
    (p.open_set.preimage (continuous_apply _)).mem_nhds hx.2] with y hy ht
  exact e y ⟨hy, ht⟩

theorem Rated.bare [c.Ready] {A : ℋ (LinearEq ι)}
    (h : B.Rated K n A) (hq : q.Valid B I) :
    ∃ M : ℝ, Ev (BareAt (q.zone B) q.J A M) := by
  obtain ⟨L, p, track, _⟩ := h.reference
  have dom := hq.region.1
  have temp : Ev (∀ x ∈ q.zone B, Temporal (B.p.tensor x)) := by
    evt [hq.sub, hq.good.solved] with sub s
    exact fun x hx => s.sol.ok.temporal_domain (sub hx)
  suffices ∃ M : ℝ, 0 < M ∧ Ev (BareAt (q.zone B) q.J A M) from
    this.imp fun _ bare => bare.2
  refine (track.mono hq.sub).to_bare ?_ dom (Ev.all ⟨isClosed_Iic, isLowerSet_Iic _⟩) ?_ ?_
  · intro x hx; rw [p]; exact (hq.good.station.temporal_inner hx).wpOf_good
  · evt [temp, h.principal] with t p
    intro x hx; rw [p]; exact (t x hx).wpOf_good
  · evt [hq.barrier (by budget c []), dom, temp, h.principal] with b d t p
    intro x hx ht
    obtain ⟨f, df, hf, pos⟩ := b x hx ht
    have tx := t x (d.closed.frontier_subset hx)
    rw [p]
    exact ⟨f, df, hf, fun v hv => pos v (tx.wpOf_timelike.mp hv)⟩

namespace Prepared

variable {A : ℋ (LinearEq ι)} {g f : ℋ (HFMax.Field ι)} (s : B.Prepared I R w K n A g f)

include s

theorem continuous : B.ContinuousLab I g := by
  unfold ContinuousLab ContinuousOn
  refine Ev.forall_imp.mpr fun x hx => ?_
  exact (s.smooth x (hx.mono fun m => (Play.Charts.lab _).mpr m)).mono
    (fun hx => hx.continuousAt.continuousWithinAt)

theorem setup [c.Ready] (hq : q.Valid B I) :
    Gain.Setup B.G K n B.b.κ (q.zone B) q.J A g f (q.price B R) w where
  large := s.rated.large
  range := s.rated.range
  pos := s.good.pos
  bare := s.rated.bare hq
  cones := hq.region.2
  ref := by
    obtain ⟨L, _, track, rate⟩ := s.rated.reference
    exact ⟨L, (track.mono hq.sub).to_through, rate⟩
  cost := hq.cost s.prices.R
  cost_large := hq.cost_large s.prices.R
  size := hq.size s.prices.envelope
  smooth := by
    unfold COn
    refine Ev.forall_imp.mpr fun x hx => s.smooth x ?_
    evt [hx, hq.sub, hq.time] with hx z t
    exact (Play.Charts.lab _).mpr ⟨z hx.1, t hx.2⟩
  split := by
    obtain ⟨T, b⟩ := s.split
    refine ⟨Gain.pair T, ?_, ?_, ?_⟩ <;> intro t ht z hz <;>
      obtain ⟨hx, p⟩ := hq.see ht hz <;>
      obtain ⟨l, h, d⟩ := b _ hx
    · simpa [DataJet.Spatial] using! l.spatial
    · simpa [DataJet.Spatial] using! (h.cost (p R)).spatial
    · have reg := (s.smooth _ hx.lab).mono fun r => r.lower (show 1 ≤ _ by decide)
      simpa using! d.difference reg l.reg
  source := by
    refine ⟨0, fun t ht z hz => ?_⟩
    simpa only [pow_zero, mul_one] using! s.source.bounds hq t ht z hz

theorem base (hx : B.Inside I x) : Ev (CAt 2 g x) :=
  (s.smooth x hx.lab).mono fun h => h.lower (by norm_num)

theorem linear [c.Ready] (low : B.Low I 1 n A) (high : B.Crude I R 1 A)
    (eqn : ∀ x : ℋ (X 4), B.Inside I x →
      Ev (pd 0 (pd 0 g) x = (A x).acc g x + f x)) :
    B.Warm I R w g := by
  have sp : B.Space I R w g := s.good.space s.prices.past (fun q hq =>
    (s.setup hq).linear (low.bounds hq) (high.bounds hq) (hq.all eqn))
  refine Crude.warm ?_ s.good s.prices s.continuous
  intro x hx
  exact DataJet.linear (s.base hx) (germ s.prices.past eqn hx) (s.good.large s.prices hx)
    (sp.local_est s.good s.prices hx) (sp _ hx) (high _ hx) (s.source _ hx)

end Prepared

theorem Prepared.nonlinear [c.Ready] {A : ℋ (LinearEq IdS)} {g f : ℋ TenF} {d : ℋ Frozen}
    (s : B.Prepared I R 1 K n A g f)
    {Q : QSym IdS (Data ℝ)} (nice : Q.Nice)
    (low : B.Low I 1 n d.data) (high : B.Crude I R 1 d.data)
    (scene : ∀ x : ℋ (X 4), B.Inside I x →
      (∃ a, Cv (g x) a ∧ Temporal (unpack a)) ∧
      Ev (d.F g x = f x ∧
        pd 0 (pd 0 g) x = (Q.rebase d.data).acc g x + f x ∧
        A x = (Q.rebase d.data).linear g x)) :
    B.Warm I R 1 g := by
  have sp : B.Space I R 1 g := s.good.space s.prices.past (fun q hq =>
    (s.setup hq).nonlinear nice (low.bounds hq) (high.bounds hq)
      (hq.all fun x hx => (scene x hx).2.mono (·.2.1))
      (hq.all fun x hx => (scene x hx).2.mono (·.2.2)))
  refine Crude.warm ?_ s.good s.prices s.continuous
  intro x hx
  exact DataJet.raw (s.base hx) (scene x hx).1
    (germ (P := fun z => d.F g z = f z) s.prices.past (fun z hz => (scene z hz).2.mono (·.1)) hx)
    (s.good.large s.prices hx)
    (sp.local_est s.good s.prices hx) (sp _ hx) (high _ hx) (s.source _ hx)

-- end internal

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
