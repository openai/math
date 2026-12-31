module

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDispatchPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Restart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Continuing through a compact slice via Sweep

Given full CEFE with tangential wall data and chosen temporal component
on a closed past half-cylinder, continue it briefly through its top slice.

The encoded PEC history itself witnesses corner compatibility. We use the
local solution theorem at that slice. To splice with the given history, rather
than extending jets through the corner we use backward uniqueness on a
small closed drained cap. This gives the full equations at the top slice with
ordinary derivatives; propagate them into a germ.

After the general argument, we transfer the result to ESU fields using
the stereographic chart, in the form we'll need for the action system:
`Rewind.Cuff.extend`.

Finally we treat the action system. Undo the split; check PEC hypotheses
including both the equations in the interior and the trace data. The wall
background supplies the required tangential flat connection. Extend the
temporal connection off-slab keeping agreement with the wall shadow;
its preservation of the fixed tractor gauge propagates the fixed tractor
in the extension, hence we can split again. Finish by adjusting to retarded
gauge via `Map.Picard`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily

section
namespace Sweep.Rewind

open _root_.Set CEFE _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

structure Match (d : Drum) (P : Problem) (u : V 4 → Raw) (κ : ℝ) (p : V 4) : Prop where
  exact : Exact u κ p 0
  thread : Thread (u p).cof 0
  time : (u p).A 0 = P.a p
  shadow : p ∈ d.wall →
    (u p).I = (P.shadow p).I ∧ pull₁ (d.tang p) (u p).A = pull₁ (d.tang p) (P.shadow p).A

structure Input (d : Drum) (P : Problem) (u : V 4 → Raw) (κ r : ℝ) : Prop where
  compact : IsCompact d.base
  α : P.α = 1
  c : P.c = 1
  force : P.force = 0
  pos : 0 < r
  right : ∀ p ∈ d.tube, |p 0| < r → P.Nice d p ∧ SmoothNear P.a p
  left : ∀ p ∈ d.tube, |p 0| < r → p 0 ≤ 0 → SmoothNear u p ∧ Match d P u κ p

structure Result (d : Drum) (P : Problem) (u v : V 4 → Raw) (κ : ℝ) (p : V 4) : Prop
    extends Match d P v κ p where
  smooth : SmoothNear v p
  overlap : p 0 ≤ 0 → v p = u p
  wall : p ∈ d.wall → pull₂ (d.tang p) (map₂ (insertJ (v p).I) (v p).r) = 0

variable {d : Drum} {P : Problem} {u : V 4 → Raw} {κ r : ℝ} {p : V 4}

private lemma abs_nhds (hp : |p 0| < r) : ∀ᶠ q in 𝓝 p, |q 0| < r :=
  (continuous_apply _).abs.continuousAt.eventually (gt_mem_nhds hp)

/-! ## The one-sided PEC solution -/

def load (u : V 4 → Raw) : V 4 → State := Reduction.readState ∘ u

lemma smooth_load [StateAPI] (hu : SmoothNear u p) (ht : Thread (u p).cof 0) :
    SmoothNear (load u) p := by
  have c : ContDiffAt ℝ ∞ Raw.cof (u p) := by poly_fam
  have h : ∀ᶠ q in 𝓝 p, Thread (u q).cof 0 :=
    (c.comp p hu.cd).continuousAt (isOpen_thread.mem_nhds ht)
  filter_upwards [hu, h] with q hq tq
  exact (Reduction.cd_readState tq.toTimeFrame).comp q hq

lemma Match.thread' (h : Match d P u κ p) : Thread (P.cof (load u) p) 0 := by
  unfold Problem.cof
  rw [← h.time]
  exact (stateOf_spatial_cof (u p)).symm ▸ h.thread

namespace Input

variable (H : Input d P u κ r)
include H

lemma valid (hp : |p 0| < r) : ∀ᶠ q in 𝓝[d.tube] p, P.Valid d q := by
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (abs_nhds hp)] with q hq ht
  exact (H.right q hq ht).1.toValid

lemma decode [WallDecode] (hp : p ∈ d.tube) (hr : |p 0| < r) (ht : p 0 < 0) :
    P.Sol d (load u) p ∧ P.raw (load u) p = u p := by
  obtain ⟨hu, h⟩ := H.left p hp hr ht.le
  have hm : ∀ᶠ q in 𝓝[d.tube] p, Match d P u κ q := by
    have hn : ∀ᶠ q in 𝓝 p, q 0 < 0 :=
      (continuous_apply _).continuousAt.eventually (gt_mem_nhds ht)
    filter_upwards [eventually_mem_nhdsWithin, (abs_nhds hr).filter_mono nhdsWithin_le_nhds,
      hn.filter_mono nhdsWithin_le_nhds] with q hq h₁ h₂
    exact (H.left q hq h₁ h₂.le).2
  have hw : p ∈ d.wall → ∀ᶠ q in 𝓝[d.wall] p, (u q).I = (P.shadow q).I ∧
      pull₁ (d.tang q) (u q).A = pull₁ (d.tang q) (P.shadow q).A := by
    intro _
    filter_upwards [eventually_mem_nhdsWithin, hm.filter_mono
      (nhdsWithin_mono _ d.wall_subset_tube)] with q hw hq using hq.shadow hw
  obtain ⟨h₁, h₂, -⟩ := sol_decode hp H.α H.c (H.valid hr) (hu.cd.of_le (by decide)) h.thread
    (hm.mono fun _ h => h.exact) (hm.mono fun _ h => h.time) hw (by rw [H.force]; rfl)
  exact ⟨h₁, h₂⟩

variable [StateAPI]

lemma smooth (hp : p ∈ d.tube) (hr : |p 0| < r) (ht : p 0 ≤ 0) :
    SmoothNear (load u) p :=
  smooth_load (H.left p hp hr ht).1 (H.left p hp hr ht).2.thread

lemma cd_resid (hp : p ∈ d.tube) (hr : |p 0| < r) (ht : p 0 ≤ 0) :
    ContDiffAt ℝ ∞ (P.resid (load u)) p :=
  Problem.cd_resid (H.smooth hp hr ht).cd (H.right p hp hr).2.cd
    ((H.right p hp hr).1.smooth_force _).cd (H.left p hp hr ht).2.thread'.det

lemma cd_gap (hw : p ∈ d.wall) (hr : |p 0| < r) (ht : p 0 ≤ 0) :
    ContDiffAt ℝ ∞ (P.gap d (load u)) p := by
  have hp := d.wall_subset_tube hw
  exact Problem.cd_gap (H.smooth hp hr ht).cd ((H.right p hp hr).1.smooth_wall hw).cd

variable [WallDecode]

lemma closed (hp : p ∈ d.tube) (hr : |p 0| < r) (ht : p 0 ≤ 0) :
    P.Sol d (load u) p ∧ P.raw (load u) p = u p := by
  obtain ⟨hu, h⟩ := H.left p hp hr ht
  obtain ⟨hn, ha⟩ := H.right p hp hr
  have hc := (H.smooth hp hr ht).cd
  have hg : Tendsto (fun t => tx t (sp p)) (𝓝[<] (p 0)) (𝓝 p) := by
    have c : ContinuousAt (fun t => tx t (sp p)) (p 0) := continuousAt_id.tx continuousAt_const
    simpa only [ContinuousWithinAt, tx_sp] using c.continuousWithinAt (s := Iio _)
  have hs : ∀ᶠ t in 𝓝[<] (p 0),
      P.Sol d (load u) (tx t (sp p)) ∧ P.raw (load u) (tx t (sp p)) = u (tx t (sp p)) := by
    filter_upwards [hg.eventually (abs_nhds hr), eventually_mem_nhdsWithin] with t hr' hl
    exact H.decode (Drum.tx_mem_tube.mpr hp) hr' (lt_of_lt_of_le hl ht)
  refine ⟨⟨hn.toValid, hc.of_le (by decide), h.thread', ?_, fun hw => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((H.cd_resid hp hr ht).continuousAt.tendsto.comp hg) tendsto_const_nhds
      (hs.mono fun _ h => h.1.eqn)
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((H.cd_gap hw hr ht).continuousAt.tendsto.comp hg) tendsto_const_nhds
      (hs.mono fun _ h => h.1.bc (Drum.tx_mem_wall.mpr hw))
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((Problem.cd_raw hc ha.cd).continuousAt.tendsto.comp hg)
      (hu.cd.continuousAt.tendsto.comp hg) (hs.mono fun _ h => h.2)

end Input

def half (d : Drum) := d.tube ∩ {p | p 0 ≤ 0}

lemma uniqueDiffOn_half : UniqueDiffOn ℝ (half d) := by
  have hc : Convex ℝ {p : V 4 | p 0 ≤ 0} :=
    fun _ hp _ hq _ _ ha hb hs => convex_Iic _ hp hq ha hb hs
  refine uniqueDiffOn_convex (d.convex_tube.inter hc) ?_
  obtain ⟨x, hx⟩ := d.interior_base_nonempty
  refine ⟨tx (-1) x, mem_interior_iff_mem_nhds.mpr (inter_mem ?_ ?_)⟩
  · exact continuous_sp.continuousAt (by simpa using mem_interior_iff_mem_nhds.mp hx)
  · exact (continuous_apply 0).continuousAt (Iic_mem_nhds (by rw [tx_zero]; norm_num))

lemma abs_zero {r : ℝ} (h : 0 < r) (x : V 3) : |tx 0 x 0| < r := by rwa [tx_zero, abs_of_nonneg le_rfl]

lemma Input.corner [WallDecode] [StateAPI] (H : Input d P u κ r)
    {x : V 3} (hx : x ∈ d.rim) :
    P.Corner d (load u ∘ tx 0) x := by
  have hw := (Drum.tx_mem_wall (t := 0)).mpr hx
  have hp := d.wall_subset_tube hw
  have hr := abs_zero H.pos x
  have hs : tx 0 x ∈ half d := ⟨hp, show (0:ℝ) ≤ 0 from le_rfl⟩
  have hf := (abs_nhds hr).filter_mono (nhdsWithin_le_nhds (s := half d))
  refine ⟨load u, (H.smooth hp hr le_rfl).cd, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, sub_self] using (FlatAt.zero (x := x) (F := State))
  · refine .of_zero_rel uniqueDiffOn_half hs (H.cd_resid hp hr le_rfl) ?_
    filter_upwards [eventually_mem_nhdsWithin, hf] with q hq hqr using
      (H.closed hq.1 hqr hq.2).1.eqn
  · refine .of_zero_rel uniqueDiffOn_half hs
      (ContDiffAt.comp _ ?_ (Drum.contDiffAt_retract hw)) ?_
    · rw [Drum.retract_eq hw]
      exact H.cd_gap hw hr le_rfl
    · have hw' := (Drum.tendsto_retract hw).eventually eventually_mem_nhdsWithin
      filter_upwards [eventually_mem_nhdsWithin, hf, hw'.filter_mono nhdsWithin_le_nhds]
        with q hq hqr hwq using (H.closed (d.wall_subset_tube hwq) hqr hq.2).1.bc hwq

/-! ## Slice geometry -/

lemma band {R : V 4 → Prop} (hc : IsCompact d.base) (hr : 0 < r)
    (h : ∀ x ∈ d.base, ∀ᶠ p in 𝓝[d.tube] (tx 0 x), R p) :
    ∃ s ∈ Ioo 0 r, ∀ p ∈ d.tube, |p 0| ≤ s → R p := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ d.base, tx t x ∈ d.tube → R (tx t x) := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    exact (txCLE 3).continuous.continuousAt.eventually
      (eventually_nhdsWithin_iff.mp (h x hx))
  obtain ⟨e, ep, he⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨s, hs, hm⟩ := exists_between (lt_min hr ep)
  refine ⟨s, ⟨hs, (lt_min_iff.mp hm).1⟩, fun p hp ht => ?_⟩
  have hd : dist (p 0) 0 < e := by
    rw [Real.dist_0_eq_abs]
    exact ht.trans_lt (lt_min_iff.mp hm).2
  simpa only [tx_sp] using he hd _ hp (Drum.tx_mem_tube.mpr hp)

variable {w : V 4 → State} {x : V 3}

lemma drain (hx : x ∈ d.base) : Drained d (P.lor w) {tx 0 x} :=
  drained_of_zero isCompact_singleton (singleton_subset_iff.mpr (Drum.tx_mem_tube.mpr hx))
    (by rintro _ rfl; rfl)

/-! ## Solve at the slice and compare on a drained past cap -/

structure Germ (d : Drum) (P : Problem) (u : V 4 → Raw) (w : V 4 → State) : Prop where
  sol : ∀ x ∈ d.base, ∀ᶠ p in 𝓝[d.tube] (tx 0 x), P.Sol d w p ∧ SmoothNear w p
  bottom : ∀ x ∈ d.base, w (tx 0 x) = load u (tx 0 x)

namespace Input

variable [StateAPI] [WallDecode] (H : Input d P u κ r)
include H

lemma germ [WP] : ∃ w, Germ d P u w := by
  refine (WP.germ (b := load u ∘ tx 0) H.compact (subset_refl _) ?_ ?_ ?_
    (fun _ _ => eventually_mem_nhdsWithin.mono fun _ => H.corner)).imp fun w h =>
      ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2.self_of_nhdsWithin hx⟩
  · intro x _
    filter_upwards [eventually_mem_nhdsWithin,
      (abs_nhds (abs_zero H.pos x)).filter_mono nhdsWithin_le_nhds] with q hq ht using H.right q hq ht
  · exact fun x hx => (H.smooth (Drum.tx_mem_tube.mpr hx) (abs_zero H.pos x) le_rfl).comp
      (Eventually.of_forall fun _ => cd_bottom)
  · exact fun x hx => (H.left _ (Drum.tx_mem_tube.mpr hx) (abs_zero H.pos x) le_rfl).2.thread'

variable [Propagation] [Lor.PathCalc]

lemma overlap (g : Germ d P u w) (hx : x ∈ d.base) :
    ∀ᶠ p in 𝓝[d.tube] (tx 0 x), p 0 ≤ 0 → P.raw w p = u p := by
  have hd : Drained d (P.lor w) {tx 0 x} := drain hx
  obtain ⟨hg, ht⟩ := Dispatch.plumb_tracks (P := P) (w := w) hd.sub
    (by rintro _ rfl; exact (g.sol x hx).mono fun _ h => h.1)
  let U := {p | P.Sol d w p ∧ |p 0| < r}
  obtain ⟨L, hl, he, hn⟩ := hd.grow (U := U) hg ht (by
    rintro _ rfl
    exact ((g.sol x hx).mono fun _ h => h.1).and
      ((abs_nhds (abs_zero H.pos x)).filter_mono nhdsWithin_le_nhds))
  have dl : Drained d (P.lor w) L := Ultra.ev_const.mp he
  have hu := Dispatch.unique_closed (u := load u) H.α dl.past.toEmpty
    (fun _ h => ⟨(hl h.1).1, (H.closed (dl.sub h.1) (hl h.1).2 h.2).1⟩)
    (fun y h => g.bottom y (Drum.tx_mem_tube.mp (dl.sub h.1))) (fun _ h => h.elim)
  filter_upwards [hn _ rfl] with p hp ht
  rw [← (H.closed (dl.sub hp) (hl hp).2 ht).2]
  unfold Problem.raw
  rw [hu p ⟨hp, ht⟩]

lemma full_bottom (g : Germ d P u w) (hx : x ∈ d.base) :
    P.Full w κ (tx 0 x) := by
  have hp := (Drum.tx_mem_tube (t := 0)).mpr hx
  have ht : tx 0 x 0 ≤ 0 := le_rfl
  have hs : tx 0 x ∈ half d := ⟨hp, ht⟩
  have he : P.raw w =ᶠ[𝓝[half d] (tx 0 x)] u := by
    filter_upwards [(H.overlap g hx).filter_mono (nhdsWithin_mono _ inter_subset_left),
      eventually_mem_nhdsWithin] with p h h' using h h'.2
  have eq := he.self_of_nhdsWithin hs
  obtain ⟨hu, h⟩ := H.left _ hp (abs_zero H.pos x) ht
  have du := hu.cd.differentiableAt (by decide)
  have dw := ((g.sol x hx).self_of_nhdsWithin hp).1.cd_raw.differentiableAt (by decide)
  refine ⟨⟨eq.symm ▸ h.exact.det, eq.symm ▸ h.exact.normEq, ?_⟩, ?_⟩
  · rw [← h.exact.eqn, unsplitAt_eq du, unsplitAt_eq dw, eq,
      parts_congr_rel uniqueDiffOn_half hs dw du he]
  · rw [g.bottom x hx]
    rfl

lemma full (g : Germ d P u w) (hx : x ∈ d.base) :
    ∀ᶠ p in 𝓝[d.tube] (tx 0 x), P.Full w κ p := by
  refine Propagation.full_from_feet H.α (H.c.symm ▸ one_ne_zero) (drain hx).toEmpty ?_
    (fun _ _ => eventually_mem_nhdsWithin.mono fun _ => H.full_bottom g) (fun _ h => h.elim) _ rfl
  rintro _ rfl
  exact (g.sol x hx).mono fun _ h => ⟨h.1, by rw [Problem.source, H.force]; rfl⟩

lemma result (g : Germ d P u w) (hx : x ∈ d.base) :
    ∀ᶠ p in 𝓝[d.tube] (tx 0 x), Result d P u (P.raw w) κ p := by
  filter_upwards [H.full g hx, H.overlap g hx, g.sol x hx, eventually_mem_nhdsWithin,
    (abs_nhds (abs_zero H.pos x)).filter_mono nhdsWithin_le_nhds] with p hf he h hp ht
  obtain ⟨sol, hs⟩ := h
  refine ⟨⟨hf.1, sol.thread, rfl, fun hw => ?_⟩, ?_, he, fun hw => ?_⟩
  · obtain ⟨hI, hA, -⟩ := (traceGap_iff (sol.valid.wallLaw hw).time).mp (sol.bc hw)
    exact ⟨hI, hA⟩
  · filter_upwards [hs, (H.right p hp ht).2] with q hw ha using Problem.cd_raw hw ha
  · exact Problem.wall_insert hw
      ((H.valid ht).filter_mono (nhdsWithin_mono _ d.wall_subset_tube)) (sol.bc hw)

theorem extend [WP] :
    ∃ v, ∃ s ∈ Ioo 0 r, ∀ p ∈ d.tube, |p 0| ≤ s → Result d P u v κ p := by
  obtain ⟨w, g⟩ := H.germ
  exact ⟨_, band H.compact H.pos fun _ => H.result g⟩

end Input
end Sweep.Rewind
end

section
namespace Action.Rewind

open _root_.Set CEFE _root_.Filter Adapter Sweep _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## ESU version. -/

structure Stitch (w : ESU → Raw) (a : ESU → TAlg) (u : ESU → Raw) (p : ESU) : Prop where
  error : rawError u p 0 = 0
  time : (u p).A 0 = a p
  shadow : ESU.z p = 0 → (u p).I = (w p).I ∧
    pull₁ (tangent p) (u p).A = pull₁ (tangent p) (w p).A

/-- Boundary shadow conditions, specified conveniently by Raw fields
with zero curvature variable r. In application the auxiliary field here
is (`I₀`, background connection, 0). -/
structure Pinned (w : ESU → Raw) (a : ESU → TAlg) (p : ESU) : Prop where
  time : (w p).A 0 = a p
  adap : Adapted (w p).I
  r : (w p).r = 0
  par : (rawError w p 0).E = 0
  flat : pull₂ (tangent p) (rawError w p 0).F = 0

structure Cuff (t r : ℝ) (w : ESU → Raw) (a : ESU → TAlg) (u : ESU → Raw) : Prop where
  pos : 0 < r
  cw : Cm ESU ∞ w
  ca : Cm ESU ∞ a
  wall (p : ESU) : |p.1 - t| < r → ESU.z p = 0 → Pinned w a p
  cu : Cm ESU ∞ u
  left (p : ESU) : 0 ≤ ESU.z p → |p.1 - t| < r → p.1 ≤ t →
    Stitch w a u p ∧ Thread (u p).cof 0 ∧ (u p).I.dot (u p).I = 1

/-- Conditions in the extension. The `wall` condition on the tangential trace
is for later verifying the reflection condition after splitting. -/
structure Across (w : ESU → Raw) (a : ESU → TAlg) (v : ESU → Raw) (p : ESU) : Prop
    extends Stitch w a v p where
  smooth : ∀ᶠ q in 𝓝 p, CmAt ESU ∞ v q
  wall : ESU.z p = 0 → pull₂ (tangent p) (map₂ (insertJ (v p).I) (v p).r) = 0

/-! ## Chart. -/

def chart (t : ℝ) := ESU.shift t ∘ ESU.stereo.symm
def inv (t : ℝ) := ESU.stereo ∘ ESU.shift (-t)
def J (t : ℝ) := ESU.frameJac (chart t)

local notation "d" => Drum.unit

variable {x : V 4} {p : ESU}

section

variable (t : ℝ)

lemma time (x) : (chart t x).1 - t = x 0 := by
  rw [chart, Function.comp_apply, ESU.stereo_symm]
  exact add_sub_cancel_right ..

lemma z (x) : ESU.z (chart t x) = defZ x := ESU.z_stereo_symm x

lemma tube_iff : 0 ≤ ESU.z (chart t x) ↔ x ∈ (d).tube := by
  rw [z, defZ_nonneg, mem_tube, mem_disk]
  rfl

lemma wall_iff : ESU.z (chart t x) = 0 ↔ x ∈ (d).wall := by
  rw [z, defZ_zero]
  rfl

variable {k : ℕ∞ω}

lemma cd (x) : CdAt (flat 4) ESU k (chart t) x :=
  (ESU.cd_shift t _).comp x (ESU.cd_stereo_symm x)

lemma jac_chart (x) :
    jac (flat 4) ESU (chart t) x = jac (flat 4) ESU ESU.stereo.symm x := by
  rw [chart, jac_comp x (ESU.cd_shift t _) (ESU.cd_stereo_symm x), ESU.jac_shift, one_mul]

lemma target (x) : x ∈ ESU.stereo.target := by rw [ESU.stereo_target]; trivial

lemma inv_chart (x) : inv t (chart t x) = x := by
  rw [inv, chart, Function.comp_apply, Function.comp_apply]
  simpa [ESU.shift] using ESU.stereo.right_inv (target x)

lemma source (h : 0 ≤ ESU.z p) : ESU.shift (-t) p ∈ ESU.stereo.source :=
  ESU.mem_stereo.mpr (ne_of_gt (add_pos_of_pos_of_nonneg one_pos h))

lemma chart_inv (h : 0 ≤ ESU.z p) : chart t (inv t p) = p := by
  rw [chart, inv, Function.comp_apply, Function.comp_apply, ESU.stereo.left_inv (source t h)]
  simp [ESU.shift]

lemma cd_inv (h : 0 ≤ ESU.z p) : ∀ᶠ q in 𝓝 p, CdAt ESU (flat 4) ∞ (inv t) q := by
  filter_upwards [(ESU.cd_shift (-t) p (k := ∞)).continuousAt.eventually
    (ESU.stereo.open_source.eventually_mem (source t h))] with q hq
  exact CdAt.comp (M := ESU) (N := ESU) (P := flat 4) (f := ESU.shift (-t))
    (g := ESU.stereo) q (ESU.isChart_stereo.cdAt hq) (ESU.cd_shift (-t) q)

lemma det (x) : IsUnit (J t x).det := by
  rw [J, ESU.frameJac, det_mul, jac_chart, isUnit_iff_ne_zero]
  refine mul_ne_zero ?_ (ESU.isChart_stereo.det_jac_symm_ne (target x))
  have h := congrArg Matrix.det (ESU.coframe_mul_frame (chart t x))
  rw [det_mul, det_one] at h
  exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)

lemma block (x) : ∃ A, J t x = ESU.spatialBlock A := by
  rw [J, ESU.frameJac, ESU.coframe, jac_chart, ← ESU.stereoSide_true,
    ESU.jac_stereoSide_symm, ← ESU.spatialBlock_mul]
  exact ⟨_, rfl⟩

lemma row (x) (B : Mat 4 4) : (J t x * B) 0 = B 0 := by
  obtain ⟨A, h⟩ := block t x
  funext i
  rw [h, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [ESU.spatialBlock_zero_zero, ESU.spatialBlock_zero_succ]

lemma col (x) : (J t x).col 0 = Pi.single 0 1 := by
  obtain ⟨A, h⟩ := block t x
  rw [h]
  funext i
  rw [col_apply]
  cases i using Fin.cases <;> simp [ESU.spatialBlock_zero_zero, ESU.spatialBlock_succ_zero]

lemma thread (x) {A} (h : Thread A 0) : Thread (A * J t x) 0 := by
  refine ⟨⟨by rw [det_mul]; exact mul_ne_zero h.det (det t x).ne_zero, ?_⟩, ?_⟩
  · rw [← row t x (A * J t x)⁻¹, Matrix.mul_inv_rev, ← mul_assoc,
      Matrix.mul_nonsing_inv _ (det t x), one_mul]
    exact h.dt
  · have h' : (CEFE.join 1 0 : V 4) = Pi.single 0 1 := by
      rw [join_eq_tx]
      funext i; cases i using Fin.cases <;> simp
    rw [← mulVec_mulVec, h', mulVec_single_one, col, ← h']
    exact h.time

lemma pull_time {E : Type} [AddCommGroup E] [Module ℝ E] (x) (a : Frm E) :
    pull₁ (J t x) a 0 = a 0 := by
  rw [pull₁, push, sum4_eq]
  change ∑ i, (J t x).col 0 i • a i = a 0
  rw [col, Fin.sum_univ_succ]
  simp

variable [GeoExterior]

lemma normal (hx : x ∈ (d).wall) :
    (ESU.I₀ (chart t x)).n ᵥ* J t x = (d).conormal x := by
  have hz : sph.factor (sp x) = 1 :=
    sub_eq_zero.mp (defZ_zero.mpr hx)
  have hp : parts defZ x = (d).conormal x := by
    funext i
    have h := jac_defZ x (Pi.single i 1)
    rw [jac_mulVec, hz, one_pow, one_mul] at h
    rw [← dotProduct_single_one ((d).conormal x), Drum.conormal_dot,
      Drum.unit, Drum.normal, inv_one]
    beta_reduce
    rw [neg_smul, one_smul, neg_dotProduct]
    exact h
  have e : Ed ESU.z (chart t x) = (ESU.I₀ (chart t x)).n := funext (Ederiv_z _)
  rw [← funext (z t), parts_comp_frameJac (ESU.cm_z _) (cd t _), e, pull₁, push_eq_mulVec,
    mulVec_transpose] at hp
  exact hp

variable [EdgeAPI]

lemma tang (hx : x ∈ (d).wall) :
    tangent (chart t x) * (J t x * (d).tang x) = J t x * (d).tang x := by
  rw [EdgeAPI.tangent_eq ((wall_iff t).mpr hx), sub_mul, one_mul, vecMulVec_mul,
    ← vecMul_vecMul, normal t hx, ← mulVec_transpose, Drum.tang_transpose,
    Drum.tang_conormal hx, vecMulVec_zero, sub_zero]

lemma untang (hx : x ∈ (d).wall) :
    (J t x * (d).tang x) * ((J t x)⁻¹ * tangent (chart t x)) = tangent (chart t x) := by
  have hz := (wall_iff t).mpr hx
  have hn : (d).conormal x ᵥ* ((J t x)⁻¹ * tangent (chart t x)) = 0 := by
    rw [← normal t hx, vecMul_vecMul, ← mul_assoc, mul_nonsing_inv _ (det t x), one_mul,
      ← mulVec_transpose, EdgeAPI.tangent_symm hz, EdgeAPI.tangent_n hz]
  rw [mul_assoc, Drum.tang_eq, sub_mul, one_mul, vecMulVec_mul, hn, vecMulVec_zero, sub_zero,
    ← mul_assoc, mul_nonsing_inv _ (det t x), one_mul]

end

open Sweep.TwoForm

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pull₁_linear (M : Mat 4 4) : IsLinearMap ℝ (pull₁ (E := E) M) := by poly_fam
lemma pull₁_zero (M : Mat 4 4) : pull₁ M (0 : Frm E) = 0 :=
  (pull₁_linear M).map_zero

lemma pull₃_zero (M : Mat 4 4) : pull₃ M (0 : Tri E) = 0 :=
  map_zero (pull₃L M)
end

lemma insert_linear (I : Tcr) : IsLinearMap ℝ (CEFE.map₂ (insertJ I)) := by poly_fam

lemma resF_zero (I : Tcr) (A dA) : resF I A 0 dA = curv A dA := by
  rw [resF, (insert_linear _).map_zero, sub_zero]

lemma pullRes_zero (M : Mat 4 4) : pullRes M 0 = 0 :=
  Prod.ext (pull₁_zero M) (Prod.ext (pull₂_zero M) (Prod.ext (pull₃_zero M) (pull₃_zero M)))

lemma pullRes_iff (M : Mat 4 4) (e : Res) (h : IsUnit M.det) : pullRes M e = 0 ↔ e = 0 := by
  have hm : pullRes M⁻¹ (pullRes M e) = pullRes (M * M⁻¹) e := by
    rw [pullRes.eq_def (M * M⁻¹), pull₁_mul, pull₂_mul, pull₃_mul, pull₃_mul]; rfl
  rw [mul_nonsing_inv _ h, pullRes.eq_def 1, pull₁_one, pull₂_one, pull₃_one, pull₃_one] at hm
  exact ⟨fun he => show e = _ from hm.symm.trans (by rw [he, pullRes_zero]), fun he => he.symm ▸ pullRes_zero M⟩

variable {t r : ℝ} {w u : ESU → Raw} {a : ESU → TAlg}

lemma unsplit [RawAPI] (h : CmAt ESU ∞ u (chart t x)) :
    unsplitAt (rawPull (chart t) u) x 0 = pullRes (J t x) (rawError u (chart t x) 0) := by
  simpa only [J, pull₃_zero] using unsplit_rawPull (cd t x) (h.of_le (by decide)) 0

def problem (t : ℝ) (w : ESU → Raw) (a : ESU → TAlg) : Problem where
  a := a ∘ chart t
  shadow := shadowOf ∘ rawPull (chart t) w

variable [RawAPI] [GeoExterior] [EdgeAPI]

lemma Pinned.wallLaw (h : Pinned w a (chart t x)) (hc : CmAt ESU ∞ w (chart t x))
    (hx : x ∈ (d).wall) : (problem t w a).WallLaw d x := by
  let v := rawPull (chart t) w
  have e : (unsplitAt v x 0).E = 0 := by
    rw [unsplit hc]
    exact show pull₁ (J t x) _ = 0 by rw [h.par, pull₁_zero]
  have f : pull₂ ((d).tang x) (unsplitAt v x 0).F = 0 := by
    rw [unsplit hc]
    change pull₂ _ (pull₂ _ (rawError w (chart t x) 0).F) = 0
    rw [← pull₂_mul, ← tang t hx, pull₂_mul, h.flat, pull₂_zero]
  have vr : (v x).r = 0 := by
    change pull₂ _ _ = 0
    rw [h.r, pull₂_zero]
  have ha : (problem t w a).α = 1 := rfl
  refine ⟨⟨h.adap, ?_, ?_⟩, (pull_time ..).trans h.time, ?_⟩
  · rw [ha, Reduction.slowParts_one]
    change pull₁ _ (unsplitAt v x 0).E = 0
    rw [e, pull₁_zero]
  · change pull₂ _ (resF _ _ (v x).r _) = 0 at f
    rw [vr, resF_zero] at f
    rw [ha, Reduction.slowParts_one]
    exact f
  · change tangTr _ _ 0 = 0
    exact map_zero (tangTrL ..)

lemma Cuff.input (H : Cuff t r w a u) :
    Sweep.Rewind.Input d (problem t w a) (rawPull (chart t) u) 1 r := by
  let P := problem t w a
  have ca : ∀ y, ContDiffAt ℝ ∞ P.a y :=
    fun y => (cmAt_iff_contDiffAt (flat 4)).mp ((H.ca _).comp (M := flat 4) (p := chart t) y (cd t _))
  have cw : ∀ y, ContDiffAt ℝ ∞ P.shadow y :=
    fun y => (show ContDiff ℝ ∞ shadowOf by poly_fam).contDiffAt.comp y
      (contDiffAt_rawPull le_rfl (cd t _) (H.cw _))
  refine ⟨?_, rfl, rfl, rfl, H.pos, ?_, ?_⟩
  · exact (show (d).base = disk by ext; rw [mem_disk]; rfl).symm ▸ isCompact_disk
  · intro x _ hx
    rw [← time t x] at hx
    exact ⟨⟨⟨⟨one_pos, .inl rfl⟩, (ca x).of_le (by decide), fun _ => contDiffAt_const,
      fun _ => (cw x).of_le (by decide),
      fun hw => (H.wall _ hx ((wall_iff t).mpr hw)).wallLaw (H.cw _) hw⟩,
      fun _ => Eventually.of_forall fun _ => contDiffAt_const,
      fun _ => Eventually.of_forall cw⟩, Eventually.of_forall ca⟩
  · intro x hp hx ht
    rw [← time t x] at hx ht
    obtain ⟨s, hth, hi⟩ := H.left _ ((tube_iff t).mpr hp) hx (sub_nonpos.mp ht)
    have hth' : Thread (rawPull (chart t) u x).cof 0 := by
      rw [rawPull, pullRawAt_cof]; exact thread t x hth
    refine ⟨Eventually.of_forall fun y => contDiffAt_rawPull le_rfl (cd t _) (H.cu _),
      ⟨hth'.det, hi, ?_⟩, hth', (pull_time ..).trans s.time, fun hw => ?_⟩
    · rw [unsplit (H.cu _), s.error, pullRes_zero]
    · obtain ⟨hI, hA⟩ := s.shadow ((wall_iff t).mpr hw)
      refine ⟨hI, ?_⟩
      change pull₁ _ (pull₁ (J t x) _) = pull₁ _ (pull₁ (J t x) _)
      rw [← pull₁_mul, ← pull₁_mul, ← tang t hw, pull₁_mul (tangent _), pull₁_mul (tangent _), hA]

def unchart (t : ℝ) (v : V 4 → Raw) :=
  (fun x => pullRawAt (J t x)⁻¹ (v x)) ∘ inv t

omit [RawAPI] [GeoExterior] [EdgeAPI] in
lemma chart_unchart (t : ℝ) (v : V 4 → Raw) :
    rawPull (chart t) (unchart t v) = v := by
  funext x
  change pullRawAt (J t x) (pullRawAt (J t (inv t (chart t x)))⁻¹ (v (inv t (chart t x)))) = _
  rw [inv_chart, ← pullRawAt_mul, nonsing_inv_mul _ (det t x), pullRawAt_one]

omit [RawAPI] [EdgeAPI] in
lemma smooth_unchart {v : V 4 → Raw} (h : 0 ≤ ESU.z p) (hv : SmoothNear v (inv t p)) :
    ∀ᶠ q in 𝓝 p, CmAt ESU ∞ (unchart t v) q := by
  have ci := cd_inv t h
  filter_upwards [ci, ci.self_of_nhds.continuousAt.eventually hv] with q hq hv
  have cj : ContDiffAt ℝ ∞ (J t) (inv t q) := contDiffAt_frameJac le_rfl (cd t _)
  have cs := cd_pullRawAt (cj.matrix_inv (det t _).ne_zero) hv
  unfold unchart
  refine CmAt.comp (M := ESU) (N := flat 4) (p := inv t) q ?_ hq
  exact (cmAt_iff_contDiffAt (flat 4)).mpr cs

lemma across {v : ESU → Raw} (hc : ∀ᶠ q in 𝓝 (chart t x), CmAt ESU ∞ v q)
    (h : Sweep.Rewind.Result d (problem t w a) (rawPull (chart t) u) (rawPull (chart t) v) 1 x) :
    Across w a v (chart t x) ∧ ((chart t x).1 ≤ t → v (chart t x) = u (chart t x)) := by
  refine ⟨⟨⟨?_, (pull_time t x _).symm.trans h.time, fun hz => ?_⟩, hc, fun hz => ?_⟩, fun ht => ?_⟩
  · rw [← pullRes_iff _ _ (det t x), ← unsplit hc.self_of_nhds]
    exact h.exact.eqn
  · have hx := (wall_iff t).mp hz
    obtain ⟨hi, ha⟩ := h.shadow hx
    refine ⟨hi, ?_⟩
    rw [← untang t hx, pull₁_mul, pull₁_mul (J t x)]
    rw [pull₁_mul (J t x * _), pull₁_mul (J t x)]
    exact congrArg (pull₁ _) ha
  · have hx := (wall_iff t).mp hz
    have e (I : Tcr) (b) : pull₂ (J t x) (CEFE.map₂ (insertJ I) b) =
        CEFE.map₂ (insertJ I) (pull₂ (J t x) b) :=
      pull₂_map₂_linear (IsLinearMap.mk' (insertJ I) (by poly_fam)) ..
    rw [← untang t hx, pull₂_mul, pull₂_mul (J t x), e]
    change pull₂ _ (pull₂ _ (CEFE.map₂ (insertJ (rawPull (chart t) v x).I) (rawPull (chart t) v x).r)) = 0
    rw [h.wall hx, pull₂_zero]
  · have hx : x 0 ≤ 0 := (time t x) ▸ sub_nonpos.mpr ht
    have e : pullRawAt (J t x) (v _) = pullRawAt (J t x) (u _) := h.overlap hx
    apply_fun pullRawAt (J t x)⁻¹ at e
    rwa [← pullRawAt_mul, ← pullRawAt_mul, mul_nonsing_inv _ (det t x), pullRawAt_one, pullRawAt_one] at e

variable [StateAPI] [WallDecode] [WP] [Propagation] [Lor.PathCalc]

theorem Cuff.extend (H : Cuff t r w a u) :
    ∃ v, ∃ s ∈ Ioo 0 r, ∀ p : ESU, 0 ≤ ESU.z p → |p.1 - t| ≤ s →
      Across w a v p ∧ (p.1 ≤ t → v p = u p) := by
  obtain ⟨v, s, hs, h⟩ := H.input.extend
  refine ⟨unchart t v, s, hs, fun p hz ht => ?_⟩
  have eq := chart_inv t hz
  rw [← eq] at hz ht ⊢
  rw [time] at ht
  have hp := h _ ((tube_iff t).mp hz) ht
  refine across (smooth_unchart hz ?_) ?_
  · rw [inv_chart]
    exact hp.smooth
  · rwa [chart_unchart]

end Action.Rewind
end

section
namespace Action.Map.Restart

open _root_.Set CEFE Adapter Rewind _root_.Filter RM
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## A global splice -/

private lemma open_support {s : Set ESU} (h : IsOpen s) :
    ∃ f : ESU → ℝ, Cm ESU ∞ f ∧ (∀ p, 0 ≤ f p) ∧ (∀ p, f p ≠ 0 ↔ p ∈ s) := by
  have hi : Topology.IsEmbedding ESU.incl :=
    Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
  obtain ⟨t, ht, rfl⟩ := hi.isOpen_iff.mp h
  obtain ⟨f, rfl, hf, hs⟩ := ht.exists_contDiff_support_eq (n := ⊤)
  exact ⟨_, ESU.cm_incl.postcomp hf, fun p => (hs (mem_range_self _)).1, fun _ => Iff.rfl⟩

private lemma cutoff {s K : Set ESU} (hs : IsOpen s) (hk : IsCompact K) (h : K ⊆ s) :
    ∃ f : ESU → ℝ, Cm ESU ∞ f ∧
      (∀ p ∈ K, ∀ᶠ q in 𝓝 p, f q = 1) ∧
      (∀ p ∉ s, ∀ᶠ q in 𝓝 p, f q = 0) := by
  obtain ⟨g, hg, gn, gs⟩ := open_support hs
  obtain ⟨a, ha, hm⟩ := hk.exists_forall_le' hg.continuous.continuousOn
    (fun p hp => lt_of_le_of_ne (gn p) ((gs p).mpr (h hp)).symm)
  let r := fun p => 3 * g p / a - 1
  have hr : Cm ESU ∞ r := hg.postcomp
    (p := fun x => 3 * x / a - 1) ((contDiff_const.mul contDiff_id).div_const _ |>.sub contDiff_const)
  refine ⟨_, hr.postcomp Real.smoothTransition.contDiff, ?_, ?_⟩
  · intro p hp
    have : 1 < r p := by
      rw [show r p = _ from rfl, lt_sub_iff_add_lt, lt_div_iff₀ ha]
      linarith only [ha, hm p hp]
    exact (hr.continuous.continuousAt.eventually (le_mem_nhds this)).mono
      fun _ h => Real.smoothTransition.one_of_one_le h
  · intro p hp
    have ez : g p = 0 := not_ne_iff.mp (mt (gs p).mp hp)
    have : r p < 0 := by simp [r, ez]
    exact (hr.continuous.continuousAt.eventually (ge_mem_nhds this)).mono
      fun _ h => Real.smoothTransition.zero_of_nonpos h

variable {u w : ESU → Raw} {a : ESU → TAlg} {t r : ℝ} {p : ESU}

lemma congr [GeoExterior] {v : ESU → Raw}
    (h : Across w a u p) (he : v =ᶠ[𝓝 p] u) (hv : Cm ESU ∞ v) : Across w a v p := by
  have e := he.self_of_nhds
  refine ⟨⟨?_, by rw [e, h.time], by rw [e]; exact h.shadow⟩,
    Eventually.of_forall hv, by rw [e]; exact h.wall⟩
  rw [← h.error, rawError, rawError, e]
  congr 1
  · exact Ed_congr (he.fun_comp Raw.I)
  · exact Ed₁_congr (he.fun_comp Raw.A)
  · exact Ed₂_congr (he.fun_comp Raw.r)

section
variable [RawAPI] [GeoExterior] [EdgeAPI]
  [Sweep.StateAPI] [Sweep.WallDecode] [Sweep.WP] [Sweep.Propagation] [Lor.PathCalc]

lemma splice (H : Cuff t r w a u) :
    ∃ b ∈ Ioo t (t+r), ∃ v, Cm ESU ∞ v ∧ EqOn v u (through t) ∧
      ∀ p ∈ iSlab (Icc t b), Across w a v p := by
  obtain ⟨v, s, ⟨hs, hr⟩, h⟩ := H.extend
  obtain ⟨b, bt, bs⟩ := exists_between (lt_add_of_pos_right t hs)
  let S := interior {p : ESU | CmAt ESU ∞ v p} ∩ {p : ESU | |p.1 - t| < s}
  have ho : IsOpen S :=
    isOpen_interior.inter (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const)
  have hk := SlabLaw.compact_half (isCompact_Icc (a := t) (b := b))
  have sub : iSlab (Icc t b) ⊆ S := by
    intro p hp
    have ht : |p.1 - t| < s := by
      rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
      exact sub_lt_iff_lt_add'.mpr (lt_of_le_of_lt hp.1.2 bs)
    exact ⟨mem_interior_iff_mem_nhds.mpr (h p hp.2 ht.le).1.smooth, ht⟩
  obtain ⟨f, hf, hi, hz⟩ := cutoff ho hk sub
  let U := fun p => u p + f p • (v p - u p)
  have out (p) (hp : p ∉ S) : U =ᶠ[𝓝 p] u := by
    filter_upwards [hz p hp] with q hq using by unfold U; rw [hq, zero_smul, add_zero]
  have cu : Cm ESU ∞ U := by
    intro p
    by_cases hp : p ∈ S
    · have cv : CmAt ESU ∞ v p := interior_subset hp.1
      exact (H.cu p).add ((hf p).smul (cv.sub (H.cu p)))
    exact (H.cu p).congr_of_eventuallyEq (out p hp)
  refine ⟨b, ⟨bt, bs.trans (by gcongr)⟩, U, cu, ?_, ?_⟩
  · intro p hp
    by_cases hv : p ∈ S
    · unfold U
      rw [(h p hp.2 (le_of_lt hv.2)).2 hp.1, sub_self, smul_zero, add_zero]
    exact (out p hv).self_of_nhds
  · intro p hp
    refine congr (h p hp.2 (le_of_lt (sub hp).2)).1 ?_ cu
    filter_upwards [hi p hp] with q hq
    unfold U
    rw [hq, one_smul, add_sub_cancel]

end

/-! ## Fixed tractor and background -/

lemma act_linear (I : Tcr) : IsLinearMap ℝ (fun a : TAlg => a.act I) := by poly_fam

lemma fixes_iff [GeoExterior] (i : Fin 4) (A : TAlg) :
    Fixes p (A - ESU.A₀ i) ↔ Ed ESU.I₀ p i + A.act (ESU.I₀ p) = 0 := by
  have h : Ed ESU.I₀ p i + (ESU.A₀ i).act (ESU.I₀ p) = 0 :=
    congrFun (par_I₀ p) i
  have e : Ed ESU.I₀ p i = - (ESU.A₀ i).act (ESU.I₀ p) := eq_neg_of_add_eq_zero_left h
  rw [Fixes, e, add_comm, ← sub_eq_add_neg,
    show (A - _).act _ = _ from (act_linear (ESU.I₀ p)).map_sub A (ESU.A₀ i)]

lemma adapted [GeoExterior] (hz : ESU.z p = 0) : Sweep.Adapted (ESU.I₀ p) := by
  have hΩ : (ESU.I₀ p).Ω = 0 := hz
  have h₀ : (ESU.I₀ p).n 0 = 0 := rfl
  refine ⟨hz, ?_, h₀, ?_⟩
  · change ESU.z p / 2 = _
    rw [hz, zero_div]
  · have h := dot_I₀ p
    rwa [Tcr.dot, hΩ, mdot, h₀, mul_zero, mul_zero, zero_mul, neg_zero, zero_add, zero_add, add_zero] at h

variable [StagePt]

/-- Background (pump) in Raw variables. -/
def bg : ESU → Raw := toRaw pump
def shadow (p : ESU) : Raw := (ESU.I₀ p, (bg p).A, 0)

section
variable (ha : Ambient)
include ha

lemma bg_cm [RawAPI] : Cm ESU ∞ bg := fun p => cmAt_toRaw le_rfl (ha.smooth p)

lemma shadow_cm [RawAPI] [GeoExterior] : Cm ESU ∞ shadow :=
  cm_I₀.prodMk ((bg_cm ha).snd.fst.prodMk cm_const)

variable [SplitAPI]

lemma bg_good (p) : RawGood p (bg p) := good_toRaw (ha.good p)

lemma bg_A (p) : (bg p).A = (toSplit pump p).U := by
  have lin (I : Tcr) : IsLinearMap ℝ (insertJ₁ I) := by poly_fam
  have h := splitConn_toRaw pump p
  rw [ha.zero, splitConn, (lin _).map_zero, sub_zero, diff] at h
  exact sub_eq_iff_eq_add'.mp h

lemma bg_trace [EdgeAPI] (hz : ESU.z p = 0) (h : BackgroundWall pump p) :
    traceTwo p (bg p).r := by
  have e := splitHigh_toRaw pump p
  rw [splitHigh, splitConn_toRaw, sub_eq_iff_eq_add,
    (good_toRaw (ha.good p)).infEq] at e
  have ht (q) : traceOne q (pump q).c := by rw [ha.zero]; exact EdgeAPI.traceOne_zero _
  have hc : Cm ESU 1 (fun q => (pump q).c) := by
    rw [funext ha.zero]
    exact cm_const
  rw [bg, e]
  exact EdgeAPI.traceTwo_add (EdgeAPI.traceTwo_add
    (trace_highDiff (hc p) (fun q _ _ => ht q) le_rfl hz) h.trace)
    (trace_rShift hz (ht p) (ha.good p).fixes)

lemma pinned [GeoExterior] (hz : ESU.z p = 0) (h : BackgroundWall pump p)
    (e : (bg p).A 0 = a p) : Pinned shadow a p := by
  refine ⟨e, adapted hz, rfl, ?_, ?_⟩
  · funext i
    exact (fixes_iff i _).mp ((bg_good ha p).fixes i)
  · change pull₂ _ (resF _ (bg p).A 0 (Ed₁ (fun x => (bg x).A) p)) = 0
    rw [resF_zero, bg_A ha, funext (bg_A ha)]
    exact h.flat

end

variable {start : ℝ} {f : ESU → Phase}

structure Start (start t r : ℝ) (f : ESU → Phase) : Prop where
  ambient : Ambient
  book : Book start t f
  pos : 0 < r
  base : 0 ≤ t
  span : start ≤ t - r
  wall (p : ESU) : |p.1 - t| < r → ESU.z p = 0 → BackgroundWall pump p
  thread (p : ESU) : p ∈ through t → Thread (f p).solder 0

def pot (f : ESU → Phase) (p) := (f p).c
def A (f : ESU → Phase) (p) := (toRaw f p).A 0
def temp (t : ℝ) (f : ESU → Phase) : ESU → TAlg :=
  A pump + timeExt t (A f - A pump)

namespace Start

variable (H : Start start t r f)
include H

lemma pot_cm : Cm ESU ∞ (pot f) := H.book.smooth.snd.snd.fst

lemma pot_wall (ht : p.1 ≤ t) (hz : ESU.z p = 0) : traceOne p (pot f p) := by
  have h := (H.book.wall p ht hz).c
  change traceOne p (_ - (pump p).c) at h
  rwa [H.ambient.zero, sub_zero] at h

variable [SplitAPI]

lemma good (hp : p ∈ through t) : RawGood p (toRaw f p) :=
  good_toRaw (H.book.good p hp)

lemma tangentA (ht : p.1 ≤ t) (hz : ESU.z p = 0) :
    pull₁ (tangent p) (toRaw f p).A = pull₁ (tangent p) (bg p).A := by
  have he := (edge_iff hz (H.book.good p (wall_mem ht hz)) H.ambient.zero
    (H.pot_wall ht hz) (trace_highDiff ((H.pot_cm p).of_le (by decide))
      (fun _ => H.pot_wall) ht hz)).mp (H.book.wall p ht hz)
  have h : pull₁ (tangent p) ((toRaw f p).A - (bg p).A) = 0 := he.vanishes
  rwa [(pull₁_linear _).map_sub, sub_eq_zero] at h

lemma temp_wall (hz : ESU.z p = 0) : (bg p).A 0 = temp t f p := by
  have ht (q : ESU) (h : q.1 ≤ t) (hq : ESU.z q = 0) : (A f - A pump) q = 0 := by
    have he := congrFun (H.tangentA h hq) 0
    rw [tangent_time, tangent_time] at he
    exact sub_eq_zero.mpr he
  rw [temp, Pi.add_apply, timeExt_zero (fun _ h => ht _ h hz), add_zero]
  rfl

lemma fixes [StabilizerAPI] (hz : 0 ≤ ESU.z p) : Fixes p (temp t f p - ESU.A₀ 0) := by
  have h (q : ESU) (hq : q ∈ through t) : Fixes q ((A f - A pump) q) := by
    have h := fixes_sub ((H.good hq).fixes 0) ((bg_good H.ambient q).fixes 0)
    rwa [diff, diff, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right] at h
  rw [temp, Pi.add_apply, add_sub_right_comm]
  exact fixes_add ((bg_good H.ambient p).fixes 0) (timeExt_fixes (fun s hs => h (s, p.2) ⟨hs, hz⟩))

variable [RawAPI]

omit [SplitAPI] in
lemma raw_cm : Cm ESU ∞ (toRaw f) := fun p => cmAt_toRaw le_rfl (H.book.smooth p)

lemma cuff [GeoExterior] [HalfTheory] : Cuff t r shadow (temp t f) (toRaw f) := by
  have cp : Cm ESU ∞ (A pump) := (bg_cm H.ambient).snd.fst.apply 0
  have cf : Cm ESU ∞ (A f) := H.raw_cm.snd.fst.apply 0
  refine ⟨H.pos, shadow_cm H.ambient, cp.add (timeExt_cm _ (fun p _ => cf.sub cp p)),
    fun p hr hz => pinned H.ambient hz (H.wall p hr hz) (H.temp_wall hz), H.raw_cm,
    fun p hz hr ht => ?_⟩
  have hp : p ∈ through t := ⟨ht, hz⟩
  refine ⟨⟨?_, ?_, fun hw => ⟨(H.good hp).infEq, H.tangentA ht hw⟩⟩, ?_, ?_⟩
  · have h : start ≤ p.1 := by linarith only [H.span, (abs_lt.mp hr).1]
    exact (rawError_toRaw_eq_zero_iff ((H.book.smooth p).of_le (by decide))).mpr
      (H.book.actual p ⟨⟨h, ht⟩, hz⟩)
  · rw [temp, Pi.add_apply, timeExt_le ht, Pi.sub_apply, add_sub_cancel]; rfl
  · rw [toRaw_cof]
    exact H.thread p hp
  · rw [(H.good hp).infEq, dot_I₀]

end Start

/-! ## Keep the fixed tractor -/

variable {b : ℝ} {v : ESU → Raw}

omit [StagePt] in
lemma transport {g h : ESU → Tcr}
    (cg : Cm ESU ∞ g) (ch : Cm ESU ∞ h) (ca : Continuous a)
    (e : EqOn g h (through t))
    (der : ∀ p ∈ iSlab (Icc t b),
      Ed g p 0 + (a p).act (g p) = 0 ∧ Ed h p 0 + (a p).act (h p) = 0) :
    EqOn g h (through b) := by
  rintro ⟨τ, x⟩ hp
  rcases le_total τ t with ht|ht
  · exact e ⟨ht, hp.2⟩
  let R (s : ℝ) := (s, x)
  have c : Continuous R := continuous_id.prodMk continuous_const
  let V (s : ℝ) : Tcr →L[ℝ] Tcr := - LinearMap.toContinuousLinearMap
    (IsLinearMap.mk' ((a (R s)).act) (by poly_fam))
  have cv : Continuous V := continuous_clm_apply.mpr fun I =>
    ((LinearMap.toContinuousLinearMap ((act_linear I).mk' _)).continuous.comp (ca.comp c)).neg
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := t) (b := b)).exists_bound_of_continuousOn cv.continuousOn
  refine ODE_solution_unique_of_mem_Icc_right (v := fun s => V s) (s := fun _ => univ)
    (K := K.toNNReal) ?_ (cg.continuous.comp c).continuousOn ?_ (fun _ _ => trivial)
    (ch.continuous.comp c).continuousOn ?_ (fun _ _ => trivial) (e (x := R t) ⟨show t ≤ t from le_rfl, hp.2⟩) ⟨ht, hp.1⟩
  · intro s hs
    apply LipschitzWith.lipschitzOnWith
    apply (V s).lipschitzWith.weaken
    exact (hK s (Ico_subset_Icc_self hs)).trans (le_max_left K 0)
  · intro s hs
    have e₁ : Ederiv 0 g (R s) = V s (g (R s)) :=
      eq_neg_of_add_eq_zero_left (der (R s) ⟨Ico_subset_Icc_self hs, hp.2⟩).1
    exact e₁ ▸ (hasDerivAt_Ederiv ((cg (R s)).of_le (by decide))).hasDerivWithinAt
  · intro s hs
    have e₂ : Ederiv 0 h (R s) = V s (h (R s)) :=
      eq_neg_of_add_eq_zero_left (der (R s) ⟨Ico_subset_Icc_self hs, hp.2⟩).2
    exact e₂ ▸ (hasDerivAt_Ederiv ((ch (R s)).of_le (by decide))).hasDerivWithinAt

structure Mid (start t r : ℝ) (f : ESU → Phase) (b : ℝ) (v : ESU → Raw) : Prop
    extends Start start t r f where
  end_mem : b ∈ Ioo t (t+r)
  smooth : Cm ESU ∞ v
  overlap : EqOn v (toRaw f) (through t)
  across : ∀ p ∈ iSlab (Icc t b), Across shadow (temp t f) v p

namespace Mid

variable (H : Mid start t r f b v)
include H

lemma par (hp : p ∈ iSlab (Icc t b)) (i) :
    Ed (fun x => (v x).I) p i + ((v p).A i).act (v p).I = 0 :=
  congrFun (congrArg Res.E (H.across p hp).error) i

variable [SplitAPI] [StabilizerAPI] [GeoExterior]

lemma tractor : EqOn (fun x => (v x).I) ESU.I₀ (through b) := by
  refine transport (t := t) (a := fun q => (v q).A 0) H.smooth.fst cm_I₀ (H.smooth.snd.fst.apply 0).continuous ?_ ?_
  · intro p hp
    change (v p).I = _
    rw [H.overlap hp]
    exact (H.toStart.good hp).infEq
  exact fun p hp => ⟨H.par hp 0,
    (H.across p hp).time.symm ▸ (fixes_iff 0 _).mp (H.toStart.fixes hp.2)⟩

lemma right_good (hp : p ∈ iSlab (Icc t b)) : RawGood p (v p) := by
  have h : p ∈ through b := ⟨hp.1.2, hp.2⟩
  refine ⟨H.tractor h, fun i => (fixes_iff i _).mpr ?_⟩
  have he : Ed (fun x => (v x).I) p i = Ed ESU.I₀ p i :=
    through_der H.smooth.fst cm_I₀ H.tractor i h
  rw [← he, ← H.tractor h]
  exact H.par hp i

variable [EdgeAPI]

lemma right_edge (hp : p ∈ iSlab (Icc t b)) (hz : ESU.z p = 0) :
    RawEdge p (v p - bg p) := by
  have ht : |p.1 - t| < r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
    exact sub_lt_iff_lt_add'.mpr (hp.1.2.trans_lt H.end_mem.2)
  have g := H.across p hp
  have trace : traceTwo p (v p).r := by
    rw [EdgeAPI.traceTwo_iff hz, ← (H.right_good hp).infEq]
    exact g.wall hz
  refine ⟨?_, EdgeAPI.traceTwo_sub trace (bg_trace H.ambient hz (H.wall p ht hz))⟩
  change pull₁ _ ((v p).A - (bg p).A) = 0
  rw [(pull₁_linear _).map_sub, sub_eq_zero]
  exact (g.shadow hz).2

end Mid

/-! ## Return to action fields -/

def extendPot (t : ℝ) (f : ESU → Phase) := timeExt t (pot f)

def lift (t : ℝ) (f : ESU → Phase) (v : ESU → Raw) : ESU → Phase :=
  resplit (extendPot t f) v

namespace Mid
variable [HalfTheory] (H : Mid start t r f b v)
include H

lemma extend_cm : Cm ESU ∞ (extendPot t f) :=
  timeExt_cm t fun _ _ => H.toStart.pot_cm _

variable [SplitAPI]

lemma lift_cm : Cm ESU ∞ (lift t f v) :=
  fun p => cmAt_resplit le_rfl (H.extend_cm p) (H.smooth p)

lemma lift_overlap : EqOn (lift t f v) f (through t) := by
  have e : EqOn (extendPot t f) (pot f) (through t) := fun _ hp => timeExt_le hp.1
  intro p hp
  rw [lift, resplit, H.overlap hp, e hp,
    highDiff_eqOn H.extend_cm H.toStart.pot_cm (slab_thick _) e hp]
  exact resplit_toRaw (H.book.good p hp)

variable [StabilizerAPI] [GeoExterior]

lemma lift_actual (hp : p ∈ iSlab (Icc t b)) : residual (lift t f v) p = 0 := by
  change phaseError (resplit _ _) _ 0 = 0
  rw [phaseError_resplit ((H.extend_cm p).of_le (by decide)) ((H.smooth p).of_le (by decide))
      (closure_mono (interior_mono H.tractor) (slab_thick b (show p ∈ through b from ⟨hp.1.2, hp.2⟩))),
    (H.across p hp).error, (linear_toPhaseError _).map_zero]

omit [HalfTheory] in
lemma lift_good (hp : p ∈ iSlab (Icc t b)) : (lift t f v p).Good p :=
  good_resplitAt (H.right_good hp) _ _

variable [EdgeAPI]

lemma lift_edge (hp : p ∈ iSlab (Icc t b)) (hz : ESU.z p = 0) :
    Edge p (lift t f v p - pump p) := by
  have trace (q) (hq : ESU.z q = 0) : traceOne q (extendPot t f q) :=
    timeExt_trace fun s hs => H.toStart.pot_wall (p := (s, q.2)) hs hq
  rw [edge_iff hz (H.lift_good hp) H.ambient.zero (trace p hz)
    (trace_highDiff ((H.extend_cm p).of_le (by decide)) (fun _ _ => trace _) le_rfl hz)]
  rw [lift, toRaw_resplit (u := v) (H.right_good hp).infEq]
  exact H.right_edge hp hz

lemma lift_book : Book start b (lift t f v) := by
  have left := book_congr H.base H.book H.lift_cm H.lift_overlap.symm
  refine ⟨left.smooth, left.before, ?_, ?_, ?_⟩
  · intro p hp
    rcases le_total p.1 t with h|h
    · exact left.good p ⟨h, hp.2⟩
    · exact H.lift_good ⟨⟨h, hp.1⟩, hp.2⟩
  · intro p hp hz
    rcases le_total p.1 t with h|h
    · exact left.wall p h hz
    · exact H.lift_edge ⟨⟨h, hp⟩, hz.ge⟩ hz
  · intro p hp
    rcases le_total p.1 t with h|h
    · exact left.actual p ⟨⟨hp.1.1, h⟩, hp.2⟩
    · exact H.lift_actual ⟨⟨h, hp.1.2⟩, hp.2⟩

end Mid

/-! ## Return to retarded gauge -/

omit [StagePt] in
lemma room {P : ESU → Prop} (ht : t < b)
    (h : ∀ p : ESU, p.1 = t → 0 ≤ ESU.z p → ∀ᶠ q in 𝓝 p, P q) :
    ∃ s ∈ Ioo t b, ∀ p ∈ iSlab (Icc t s), P p := by
  have hc : IsCompact {x : S3 | 0 ≤ ESU.z (t, x)} :=
    (isClosed_le continuous_const
      ((ESU.cm_z (k := ∞)).continuous.comp (continuous_const.prodMk continuous_id))).isCompact
  have he : ∀ᶠ τ in 𝓝 t, ∀ x : S3, 0 ≤ ESU.z (t, x) → P (τ, x) :=
    hc.eventually_forall_of_forall_eventually (P := fun τ x => P (τ, x))
      (fun x => h (t, x) rfl)
  obtain ⟨l, r, ⟨hl, hr⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hr ht)
  obtain ⟨hsr, hsb⟩ := lt_min_iff.mp hs'
  exact ⟨s, ⟨hs, hsb⟩, fun p hp =>
    e ⟨hl.trans_le hp.1.1, hp.1.2.trans_lt hsr⟩ _ hp.2⟩

omit [StagePt] in
lemma cd_solder : ContDiff ℝ ∞ Phase.solder := by poly_fam

lemma source (ht : t < b) (hb : Book start b f)
    (hd : ∀ p ∈ through t, (f p).solder.det ≠ 0) :
    ∃ R ∈ Ioo t b, Source R f := by
  have he : Continuous (fun p => (f p).solder.det) :=
    (cd_solder.continuous.comp hb.smooth.continuous).matrix_det
  obtain ⟨R, hR, h⟩ := room (P := fun p => (f p).solder.det ≠ 0) ht (fun p hp hz =>
    he.continuousAt.eventually (eventually_ne_nhds (hd p ⟨hp.le, hz⟩)))
  refine ⟨R, hR, ⟨hb.smooth, hb.before, fun p hp => hb.good p (through_mono hR.2.le hp),
    fun p hp => hb.wall p (hp.trans hR.2.le), ?_⟩, ?_⟩
  · exact fun _ hp => (not_lt_of_ge (hp.1.1.trans hp.1.2) (lt_add_one R)).elim
  intro p hp
  rcases le_total p.1 t with e|e
  · exact hd p ⟨e, hp.2⟩
  · exact h p ⟨⟨e, hp.1⟩, hp.2⟩

variable [Kinematics] [SplitAPI] [ChangeAPI] [StabilizerAPI]
  [Primitive] [Recovery] [RawAPI]

lemma self_solution (ha : Ambient) (ht : t < b) (hb : Source b f) (hg : Gauged t f) :
    Solution b f t 0 (pot f) := by
  have cp : Cm ESU ∞ (pot f) := hb.smooth.snd.snd.fst
  refine ⟨⟨cm_const, cp, eqOn_refl .., ?_, fun p _ => fixes_zero p, fun _ _ _ => rfl, ?_⟩,
    admissible_zero ht, ?_⟩
  · exact fun p hp => (congrArg Phase.c (hb.before hp)).trans (ha.zero p)
  · intro p hp hz
    have h := (hb.wall p (hp.trans ht.le) hz).c
    change traceOne p (_ - (pump p).c) at h
    rwa [ha.zero, sub_zero] at h
  · refine gauged_congr ha hb.smooth (cm_gauging cm_const cp hb.smooth) (fun p hp => ?_) hg
    exact (gauging_id cm_const cp hb.smooth (slab_thick t) (eqOn_refl ..)
      (fun _ _ => rfl) hp (hb.good p (through_mono ht.le hp))).symm

variable [Picard]

/-- Given a longer history, restore retarded gauge. Possibly shortens
it again, but ends strictly later than the input gauged segment. -/
lemma restore (ha : Ambient) (ht : t ∈ Ico 0 b) (ha' : start < t)
    (hb : Book start b f) (hd : ∀ p ∈ through t, (f p).solder.det ≠ 0)
    (hg : Gauged t f) :
    ∃ s, t < s ∧ ∃ g, Book start s g ∧ Gauged s g ∧ EqOn g f (through t) := by
  obtain ⟨R, hR, src⟩ := source ht.2 hb hd
  have self := self_solution ha hR.1 src hg
  have htr : t ∈ Ico 0 R := ⟨ht.1, hR.1⟩
  obtain ⟨s, hs, σ, c, h⟩ := Picard.extend ha src htr self
  obtain ⟨σ0, c0⟩ := Picard.uniq ha src htr (h.mono hs.1.le) self
  have e : EqOn (moved σ) id (through t) := fun p hp => by rw [moved, σ0 hp, Pi.zero_apply, via_zero, id]
  have hm : Continuous (fun p => (moved σ p).1) :=
    continuous_fst.comp (continuous_iff_continuousAt.mpr
      (fun p => (cdAt_moved le_rfl (h.cm p)).continuousAt))
  obtain ⟨s', hs', ha''⟩ := room (P := fun p => start ≤ (moved σ p).1) hs.1 (fun p hp hz =>
    hm.continuousAt.eventually (le_mem_nhds (by beta_reduce; rw [e ⟨hp.le, hz⟩, id, hp]; exact ha')))
  have hr := h.mono hs'.2.le
  have hi : Input R s' (pair σ c) := ⟨hr.toChange, hr.toAdmissible⟩
  refine ⟨s', hs'.1, gauging σ c f, Picard.book ha src
    ⟨ht.1.trans hs'.1.le, hs'.2.trans hs.2⟩ hr ?_, hr.gauged, fun p hp => ?_⟩
  · intro p hp
    have top : moved σ p ∈ through b := through_mono hR.2.le
      (hi.mem (p := p) ⟨hp.1.2, hp.2⟩)
    refine hb.actual _ ⟨⟨?_, top.1⟩, top.2⟩
    rcases le_total p.1 t with he|he
    · rw [e ⟨he, hp.2⟩]; exact hp.1.1
    exact ha'' p ⟨⟨he, hp.1.2⟩, hp.2⟩
  · exact gauging_id h.cm h.cm_c hb.smooth (slab_thick t) σ0 c0 hp
      (hb.good p (through_mono ht.2.le hp))

variable [HalfTheory] [GeoExterior] [EdgeAPI]
  [Sweep.StateAPI] [Sweep.WallDecode] [Sweep.WP] [Sweep.Propagation] [Lor.PathCalc]

omit [StagePt] in
theorem make : Restart where
  local_extension ha start t f hw ht hat hb hg hth := by
    obtain ⟨ε, hε, hw⟩ := Metric.eventually_nhds_iff.mp hw
    let r := min ε (t-start)
    have H : Start start t r f :=
      ⟨ha, hb, lt_min hε (sub_pos.mpr hat), ht,
        le_sub_comm.mpr (min_le_right ..),
        fun p hp => hw ((Real.dist_eq _ _).symm ▸ hp.trans_le (min_le_left ..)) p rfl,
        hth⟩
    obtain ⟨b, hb', v, hv, he, hw⟩ := splice H.cuff
    have m : Mid start t r f b v := ⟨H, hb', hv, he, hw⟩
    obtain ⟨s, hs, g, hbook, hgau, he⟩ := restore ha ⟨ht, hb'.1⟩ hat m.lift_book
      (fun p hp => by rw [m.lift_overlap hp]; exact (hth p hp).det)
      (gauged_congr ha hb.smooth m.lift_cm m.lift_overlap.symm hg)
    exact ⟨s, hs, g, hbook, hgau, he.trans m.lift_overlap⟩

end Action.Map.Restart
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Action.Map.Restart.make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
