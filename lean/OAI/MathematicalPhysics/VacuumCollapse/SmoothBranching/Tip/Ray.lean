module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Diamond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Slope.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The limit ray

Consider expanding windows with a boosted-chart segment reaching through
each window, of length tending to zero, in the configuration produced
by the packing argument in a later file. Use the slice coordinate in
the chamber as parameter. By compactness we get a limit causal path
on a whole forward half-line.

At any point of the limit path we can set up the local normal-patch
experiment of `Diamond` on a short subsegment around that point:
radial outflow kept us in the interior. Hence the limit path
is a null geodesic with flat tide. We express this conclusion in
the language of slope dynamics to contradict the stationary tide
test.

The second part of this file prepares for the packing argument: how a
chart segment which doesn't lift in the window yields a segment
spanning the window by first exit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped RealArith

open Lor
open scoped FastInstances FastInstances.Elementwise
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

local notation "M" => flat 4
local notation "E" => V 4

open World

def slice (p : E) : ℝ := p 0
def switched (p : E) : ℝ := switch p 0

lemma cont_sp : Continuous (sp : E → V 3) := (txCLE 3).symm.continuous.snd

lemma continuous_slice : Continuous slice := continuous_apply _
lemma continuous_switched : Continuous switched :=
  continuous_slice.comp continuous_switch

def tube (a b : ℝ) : Set E := {p | slice p ∈ Icc a b ∧ sp p ∈ disk}

variable {a b : ℝ} {x : E}

lemma tube_compact : IsCompact (tube a b) := by
  exact (txCLE 3).symm.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_disk)

structure Outflow (g : Lor M) (U : Set E) : Prop where
  time : g.TemporalOn slice U
  out : ∀ x ∈ U, rad (sp x) = rim → g.TemporalAt switched x

structure View where
  O : Set E
  h : Lor M
  e : OpenPartialHomeomorph E E
  c : Cone 4
  d : Cone 4

structure Window extends View where
  b : ℝ
  v : E
  δ : ℝ
  p : ℝ → E
  r : ℝ → ℝ

structure View.Good (w : View) (g : Lor M) : Prop
    extends Overlap g w.h w.O box w.e, Sandwich w.h w.c w.d

structure SlicePath (g : Lor M) (p : ℝ → E) (J : Set ℝ) : Prop where
  causal : g.CausalOn p J
  slice_eq : ∀ t ∈ J, slice (p t) = t
  disk_mem : ∀ t ∈ J, sp (p t) ∈ disk

structure Window.Spans (w : Window) (g : Lor M) (a : ℝ) : Prop
    extends w.toView.Good g, SlicePath g w.p (Icc a w.b) where
  sub : tube a w.b ⊆ w.O
  inside : MapsTo w.p (Icc a w.b) w.e.source
  line : ∀ t ∈ Icc a w.b, w.e (w.p t) = w.r t • w.v
  direction : w.d.time w.v
  mono : StrictMonoOn w.r (Icc a w.b)
  cont : ContinuousOn w.r (Icc a w.b)
  short : ∀ t ∈ Icc a w.b, |w.r t| ≤ w.δ

variable {ι : Type}

/-- High order convergence on a neighborhood U of all tubes;
outflow for the limiting geometry. -/
structure Setting (l : Filter ι) (G : ι → Lor M) (g : Lor M) (U : Set E)
    (a : ℝ) : Prop extends SmoothLimit l G g U, Outflow g U where
  cones : ConeConv l G g U
  covers : ∀ b, tube a b ⊆ U
  past : a < 0

structure SettingLimit (l : Ultrafilter ι) (G : ι → Lor M) (g : Lor M) (U : Set E)
    (a : ℝ) (w : ι → Window) : Prop extends Setting l G g U a where
  spans : ∀ᶠ i in l, (w i).Spans (G i) a
  long : Tendsto (fun i => (w i).b) l atTop
  outer : Tendsto (fun i => (w i).c) l (𝓝 mink)
  inner : Tendsto (fun i => (w i).d) l (𝓝 mink)
  axis_limit : Tendsto (fun i => (w i).v) l (𝓝 axis)
  small : Tendsto (fun i => (w i).δ) l (𝓝 0)

variable {g : Lor M} {G : ι → Lor M} {U N : Set E} {s t u : ℝ}

lemma Speed.mono {c : Cone 4} {k k' : ℝ} (h : Speed c k)
    (hk : 0 < k) (hle : k ≤ k') : Speed c k' :=
  fun v hv => (h v hv).trans (mul_le_mul_of_nonneg_right hle
    (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h v hv)) hk))

namespace Setting

variable {l : Filter ι} (H : Setting l G g U a)
include H

lemma temporal (hx : x ∈ U) : (g.cone x).temporal axis :=
  temporalAt_proj_iff.mp (H.time x hx)

lemma speed_tube (b : ℝ) : ∃ k, ∀ᶠ i in l, SpeedOn (G i) (tube a b) k := by
  suffices h : ∀ᶠ z in atTop ×ˢ l, SpeedOn (G z.2) (tube a b) z.1 from h.curry.exists
  refine eventually_all_compact tube_compact fun x hx => ?_
  obtain ⟨k, hk, he⟩ := speed_stable (H.temporal (H.covers _ hx))
  have lim := (H.cones x (H.covers _ hx)).comp
    (((tendsto_snd (f := (atTop : Filter ℝ))).comp tendsto_fst).prodMk tendsto_snd)
  filter_upwards [lim.eventually he,
    (tendsto_fst.comp tendsto_fst).eventually (eventually_ge_atTop k)]
    with z hz hle using hz.mono hk hle

lemma cone_limit (hx : x ∈ U) :
    g.ConeLimit (l ×ˢ 𝓝 x) (fun z => G z.1) Prod.snd x :=
  coneLimit_flat.mpr ⟨H.reg.good x hx, tendsto_snd, H.cones _ hx⟩

lemma outflow [PathTheory] (b : ℝ) : ∀ᶠ i in l, Outflow (G i) (tube a b) := by
  have h : ∀ᶠ i in l, (G i).TemporalOn slice (tube a b) :=
    eventually_all_compact tube_compact fun x hx =>
      (H.time x (H.covers _ hx)).eventually_limit (H.cone_limit (H.covers _ hx))
  have hc : IsClosed {p : E | rad (sp p) = rim} :=
    isClosed_eq (continuous_rad.comp cont_sp) continuous_const
  have h' : ∀ᶠ i in l, (G i).TemporalOn switched (tube a b ∩ {p | rad (sp p) = rim}) :=
    eventually_all_compact (tube_compact.inter_right hc) fun x hx =>
      (H.out x (H.covers _ hx.1) hx.2).eventually_limit (H.cone_limit (H.covers _ hx.1))
  filter_upwards [h, h'] with i hi hi' using ⟨hi, fun _ hx hr => hi' _ ⟨hx, hr⟩⟩

lemma reindex {κ : Type} {l' : Filter κ} {f : κ → ι} (hf : Tendsto f l' l) :
    Setting l' (G ∘ f) g U a where
  reg := H.reg
  eventually_reg := hf.eventually H.eventually_reg
  tends hx := (H.tends hx).reindex hf
  toOutflow := H.toOutflow
  cones x hx := (H.cones x hx).comp (hf.prodMap tendsto_id)
  covers := H.covers
  past := H.past

end Setting

/-- A switch test: increasing slice and switched times implies
strict radial outflow through the rim. -/
lemma rim_lt {y : E} (h₁ : slice x < slice y) (h₂ : switched x ≤ switched y)
    (hy : sp y ∈ disk) : rad (sp x) < rim := by
  rw [← not_le, ← radClock_nonneg]
  rw [switched, switch_time, switched, switch_time] at h₂
  unfold slice at h₁
  rarith [h₁, h₂, radClock_nonpos.mpr hy]

lemma tube_nhds (ht : slice x ∈ Ioo a b) (hr : rad (sp x) < rim) :
    tube a b ∈ 𝓝 x :=
  inter_mem (continuous_slice.continuousAt (Icc_mem_nhds ht.1 ht.2))
    ((continuous_rad.comp cont_sp).continuousAt (ge_mem_nhds hr))

private lemma around {S : Set ℝ} (h : S ∈ 𝓝 t) :
    ∃ s r, t ∈ Ioo s r ∧ Icc s r ⊆ S := by
  obtain ⟨s,r,-, hsr, sub⟩ := exists_Icc_mem_subset_of_mem_nhds h
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hsr
  exact ⟨_, _, hsr, sub⟩

variable {p : ℝ → E}

namespace SlicePath

variable {J : Set ℝ} (H : SlicePath g p J)
include H

lemma tube_mem (ht : t ∈ J) (hs : t ∈ Icc a b) : p t ∈ tube a b :=
  ⟨by rwa [H.slice_eq t ht], H.disk_mem _ ht⟩

lemma dist_le {k : ℝ} (hk : SpeedOn g (tube a b) k)
    (hJ : Icc a b ⊆ J) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (p s) (p t) ≤ k * dist s t := by
  wlog h : t ≤ s generalizing s t
  · rw [dist_comm, dist_comm s]; exact this ht hs (le_of_not_ge h)
  have sub := Icc_subset_Icc ht.1 hs.2

  have hc := (H.causal.mono (sub.trans hJ)).causal h
    (fun _ hu => H.tube_mem (hJ (sub hu)) (sub hu))
  rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
  refine (hk.causal hc).trans ?_
  change k * (slice (p s) - slice (p t)) ≤ _
  rw [H.slice_eq _ (hJ hs), H.slice_eq _ (hJ ht)]

lemma inside [PathTheory] (ht : J ∈ 𝓝 t) (hm : MapsTo p J U)
    (hg : g.GoodOn U) (ho : Outflow g U) : rad (sp (p t)) < rim := by
  have ht' : t ∈ J := mem_of_mem_nhds ht
  apply lt_of_le_of_ne (H.disk_mem t ht')
  intro he
  have hevent : ∀ᶠ r in 𝓝 t, g.TemporalAt switched (p r) :=
    (((H.causal.continuousOn t ht').tendsto_nhdsWithin hm).mono_left
      (nhdsWithin_eq_nhds.mpr ht).ge).eventually ((ho.out _ (hm ht') he).eventually hg (hm ht'))
  obtain ⟨s, r, ⟨hs, hr⟩, h⟩ := around (inter_mem ht hevent)
  have m {u} (hu : u ∈ Icc t r) := h (show u ∈ Icc s r from ⟨hs.le.trans hu.1, hu.2⟩)
  have hr' := (m (right_mem_Icc.mpr hr.le)).1
  have hc : g.Causal {x | g.TemporalAt switched x} (p t) (p r) :=
    (H.causal.mono (fun _ hu => (m hu).1)).causal hr.le (fun _ hu => (m hu).2)
  have hl : slice (p t) < slice (p r) := by rwa [H.slice_eq _ ht', H.slice_eq _ hr']
  exact (rim_lt hl (hc.temporal_le (fun _ h => h)) (H.disk_mem _ hr')).ne he

end SlicePath

namespace SettingLimit

variable {l : Ultrafilter ι} {w : ι → Window} (H : SettingLimit l G g U a w)

def ray (_H : SettingLimit l G g U a w) (t : ℝ) : E :=
  limUnder (l : Filter ι) (fun i => (w i).p t)

include H

lemma span (ht : a < t) : ∀ᶠ i in l, t ∈ Icc a (w i).b :=
  (H.long.eventually (eventually_ge_atTop t)).mono fun _ hi => ⟨ht.le, hi⟩

lemma point_tube (ht : a < t) : ∀ᶠ i in l, (w i).p t ∈ tube t t := by
  filter_upwards [H.spans, H.span ht] with i hi hit using hi.tube_mem hit ⟨le_rfl, le_rfl⟩

lemma point (ht : a < t) : Tendsto (fun i => (w i).p t) l (𝓝 (H.ray t)) :=
  let ⟨_, _, hm⟩ := TrialLimit.ultralimit_exists tube_compact (H.point_tube ht)
  tendsto_nhds_limUnder ⟨_, hm⟩

lemma ray_tube (ht : a < t) : H.ray t ∈ tube t t :=
  tube_compact.isClosed.mem_of_tendsto (H.point ht) (H.point_tube ht)

lemma ray_slice (ht : a < t) : slice (H.ray t) = t :=
  (H.ray_tube ht).1.2.antisymm (H.ray_tube ht).1.1

lemma maps : MapsTo H.ray (Ioi a) U := by
  intro t ht
  apply H.covers t
  exact ⟨by rw [H.ray_slice ht]; exact ⟨le_of_lt ht, le_rfl⟩, (H.ray_tube ht).2⟩

lemma joint_limit (ht : a < t) :
    Tendsto (fun z => (w z.1).p z.2) ((l : Filter ι) ×ˢ 𝓝 t) (𝓝 (H.ray t)) := by
  obtain ⟨b, hb⟩ := exists_gt t
  obtain ⟨k, hk⟩ := H.speed_tube b
  have lim : Tendsto (fun r => k * dist t r) (𝓝 t) (𝓝 0) := by
    simpa using (tendsto_const_nhds.dist (tendsto_id (x := 𝓝 t)) (a := t)).const_mul k
  refine ((H.point ht).comp tendsto_fst).congr_dist
    (squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ (lim.comp tendsto_snd))
  filter_upwards [tendsto_fst.eventually ((H.spans.and hk).and (H.span (ht.trans hb))),
    tendsto_snd.eventually (Icc_mem_nhds ht hb)] with z hz h
  exact hz.1.1.dist_le hz.1.2 (Icc_subset_Icc_right hz.2.2) ⟨ht.le, hb.le⟩ h

lemma continuous_ray : ContinuousOn H.ray (Ioi a) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply Metric.nhds_basis_closedBall.tendsto_right_iff.mpr
  intro ε he
  obtain ⟨p, hp, q, hq, eq⟩ := eventually_prod_iff.mp
    ((H.joint_limit ht).eventually (Metric.closedBall_mem_nhds _ he))
  filter_upwards [hq, Ioi_mem_nhds ht] with r hr hr'
  exact Metric.isClosed_closedBall.mem_of_tendsto (H.point hr') (hp.mono fun _ hi => eq hi hr)

lemma path [PathTheory] : SlicePath g H.ray (Ioi a) where
  causal := by
    refine causalOn_limit H.reg.toGoodOn H.maps H.continuous_ray
      (H.spans.mono fun _ hi => hi.causal) ?_ ?_
    · intro t ht
      rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht)]
      obtain ⟨b, hb⟩ := exists_gt t
      filter_upwards [tendsto_fst.eventually (H.span (lt_trans ht hb)),
        tendsto_snd.eventually (Icc_mem_nhds ht hb)]
        with z hz h using Icc_subset_Icc_right hz.2 h
    · intro t ht
      rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht)]
      exact (H.cone_limit (H.maps ht)).comp (tendsto_fst.prodMk (H.joint_limit ht))
  slice_eq _ := H.ray_slice
  disk_mem _ ht := (H.ray_tube ht).2

lemma ray_tube_nhds [PathTheory] (ht : t ∈ Ioo a b) : tube a b ∈ 𝓝 (H.ray t) :=
  tube_nhds (by rwa [H.ray_slice ht.1])
    (H.path.inside (Ioi_mem_nhds ht.1) H.maps H.reg.toGoodOn H.toOutflow)

lemma short_limit (ht : a < t) : Tendsto (fun i => (w i).r t) l (𝓝 0) :=
  squeeze_zero_norm' ((H.spans.and (H.span ht)).mono fun _ hi => hi.1.short t hi.2) H.small

lemma box_limit (ht : a < t) :
    Tendsto (fun i => (w i).e ((w i).p t)) l (𝓝 0) := by
  have h := (H.short_limit ht).smul H.axis_limit
  rw [zero_smul] at h
  exact h.congr' ((H.spans.and (H.span ht)).mono fun _ hi => (hi.1.line _ hi.2).symm)

lemma box_trap (hs : a < s) (hu : a < u) :
    ∀ᶠ i in l, Trapped (w i).h box ((w i).e ((w i).p s)) ((w i).e ((w i).p u)) := by
  obtain ⟨k, -, hk⟩ := speed_stable mink_temporal
  filter_upwards [((H.box_limit hs).prodMk_nhds (H.box_limit hu)).eventually
    (trapped_near (box_open.mem_nhds box_zero) k), H.spans, H.outer.eventually hk]
    with i h hi hk using h _ (hi.toSandwich.speed hk)

end SettingLimit

namespace Window.Spans
open AffineMap

variable {w : Window} (H : w.Spans g a)
include H

lemma displace (hs : s ∈ Icc a w.b) (hu : u ∈ Icc a w.b) :
    w.e (w.p u) - w.e (w.p s) = (w.r u - w.r s) • w.v := by
  rw [H.line s hs, H.line u hu, sub_smul]

lemma beam (hs : s ∈ Icc a w.b) (hu : u ∈ Icc a w.b) (hlt : s < u)
    (ho : IsOpen N) (m : MapsTo w.p (Icc s u) N) :
    Beam (w.e.restr N) w.d (w.p s) (w.p u) := by
  have sub := Icc_subset_Icc hs.1 hu.2
  have h : MapsTo w.p (Icc s u) (w.e.restr N).source := by
    rw [w.e.restr_source' _ ho]
    exact fun _ ht => ⟨H.inside (sub ht), m ht⟩
  have hl := H.mono hs hu hlt
  refine ⟨h (left_mem_Icc.mpr hlt.le), h (right_mem_Icc.mpr hlt.le), ?_, ?_⟩
  · intro z hz
    have hz' : lineMap (w.r s) (w.r u) z ∈ Icc (w.r s) (w.r u) :=
      (convex_Icc ..).lineMap_mem (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hz
    obtain ⟨t, ht, eq⟩ := intermediate_value_Icc hlt.le (H.cont.mono sub) hz'
    have e : lineMap (w.e (w.p s)) (w.e (w.p u)) z = w.e (w.p t) := by
      rw [H.line s hs, H.line u hu, H.line t (sub ht), eq, lineMap_apply_module,
        lineMap_apply_module, add_smul]
      simp only [smul_eq_mul, mul_smul]
    exact show lineMap (w.e (w.p s)) (w.e (w.p u)) z ∈ _ from
      e ▸ (w.e.restr N).mapsTo (h ht)
  · change w.d.time (w.e _ - w.e _)
    rw [H.displace hs hu]
    exact H.inner_good.time_smul (sub_pos.mpr hl) H.direction

end Window.Spans

/-- Tidal curvature vanishes in screen directions. -/
def FlatTide (g : Lor M) (x v : E) : Prop :=
  ∀ w, bil (g.mat x) v w = 0 → Coord.riemannApply g.mat x v w v w = 0

/-- Causal path spanning a normal-patch experiment, together with
the conclusions of the comparison. -/
structure Tested (g : Lor M) (p : ℝ → E) (s u : ℝ) (N : Set E) : Prop where
  normal : g.Normal N
  time : g.TemporalOn slice N
  path : SlicePath g p (Icc s u)
  inside : MapsTo p (Icc s u) N
  lt : s < u
  world_zero : g.world N (p s) (p u) = 0
  tide : ∀ r ∈ Ioo (0:ℝ) 1, FlatTide g (arc g N (p s) (p u) r)
    (g.flow N (g.log N (p s) (p u)) r).vec

lemma SlicePath.mono {J K} (h : SlicePath g p J) (hs : K ⊆ J) : SlicePath g p K :=
  ⟨h.causal.mono hs, fun _ ht => h.slice_eq _ (hs ht), fun _ ht => h.disk_mem _ (hs ht)⟩

namespace SettingLimit

variable {l : Ultrafilter ι} {w : ι → Window} (H : SettingLimit l G g U a w)
  [GeoAPI] [GeoConvergenceAPI] [PathTheory] [NormalAPI] [CurvatureAPI] [SecondAPI]

lemma tested (hs : a < s) (hlt : s < u) (hn : NormalLimit l G g N)
    (sub : N ⊆ U) (m : MapsTo H.ray (Icc s u) N)
    (me : ∀ᶠ i in l, N ⊆ (w i).O ∧ MapsTo (w i).p (Icc s u) N ∧
      Trapped (G i) N ((w i).p s) ((w i).p u)) :
    Tested g H.ray s u N := by
  have hu := hs.trans hlt
  have ho := hn.reg.isOpen
  have h : Experiment l G (fun i => (w i).h) N (fun i => (w i).e.restr N)
      (fun i => (w i).c) (fun i => (w i).d)
      (fun i => (w i).p s) (fun i => (w i).p u) (fun i => (w i).r u - (w i).r s)
      g (H.ray s) (H.ray u) := {
    trials := by
      filter_upwards [me, H.spans, H.span hs, H.span hu, hn.eventually_normal, H.box_trap hs hu]
        with i hm hi his hiu hn hb
      exact ⟨hi.restr hm.1 ho, hi.toSandwich, hi.beam his hiu hlt ho hm.2.1, hn, hm.2.2, hb⟩
    pos := by
      filter_upwards [H.spans, H.span hs, H.span hu] with i hi his hiu
      exact sub_pos.mpr (hi.mono his hiu hlt)
    small := by simpa using (H.short_limit hu).sub (H.short_limit hs)
    outer := H.outer
    inner := H.inner
    vertical := by
      apply H.axis_limit.congr'
      filter_upwards [H.spans, H.span hs, H.span hu] with i hi his hiu
      change _ = readout (w i).e _ _ _
      rw [readout, hi.displace his hiu, inv_smul_smul₀]
      exact (sub_pos.mpr (hi.mono his hiu hlt)).ne'
    toNormalLimit := hn
    cones _ hx := H.cones _ (sub hx)
    left := m (left_mem_Icc.mpr hlt.le)
    right := m (right_mem_Icc.mpr hlt.le)
    ne := ne_of_apply_ne slice (by rw [H.ray_slice hs, H.ray_slice hu]; exact hlt.ne)
    xlim := H.point hs
    ylim := H.point hu
  }
  exact ⟨hn.normal, H.time.mono sub, H.path.mono (fun _ ht => hs.trans_le ht.1),
    m, hlt, h.world_zero, fun _ hr _ => h.tide hr⟩

lemma exists_test (ht : a < t) :
    ∃ s u N, t ∈ Ioo s u ∧ Tested g H.ray s u N := by
  obtain ⟨b, hb⟩ := exists_gt t
  have c := interior_subset.trans (H.covers b)
  obtain ⟨N, sub, hn, hnt⟩ :=
    (H.toSmoothLimit.mono isOpen_interior c).exists_normal
      (mem_interior_iff_mem_nhds.mpr (H.ray_tube_nhds ⟨ht, hb⟩))
  have mem := hn.reg.isOpen.eventually_mem hnt
  obtain ⟨k, hk⟩ := H.speed_tube b
  have ht' := trapped_near mem k
  rw [nhds_prod_eq] at ht'
  obtain ⟨L, hL, R, hR, trap⟩ := eventually_prod_iff.mp ht'
  obtain ⟨P, hP, Q, hQ, iq⟩ := eventually_prod_iff.mp
    ((H.joint_limit ht).eventually (mem.and (hL.and hR)))
  have hc := H.continuous_ray.continuousAt (Ioi_mem_nhds ht)
  obtain ⟨s, u, hsu, su⟩ := around (inter_mem (Ioi_mem_nhds ht)
    (inter_mem hQ (hc mem)))
  have hlt := hsu.1.trans hsu.2
  have hs := su (left_mem_Icc.mpr hlt.le)
  refine ⟨s, u, N, hsu, H.tested hs.1 hlt hn (sub.trans c) (fun _ hr => (su hr).2.2) ?_⟩
  have sub' := sub.trans interior_subset
  filter_upwards [hP, hk, H.spans, H.long.eventually (eventually_ge_atTop b)]
    with i hp hk hi hb
  refine ⟨sub'.trans ((?_: tube a b ⊆ _).trans hi.sub), fun _ hr => (iq hp (su hr).2.1).1,
    trap (iq hp hs.2.1).2.1 (iq hp (su (right_mem_Icc.mpr hlt.le)).2.1).2.2 _
      (fun _ hx => hk _ (sub' hx))⟩
  exact fun _ hx => ⟨Icc_subset_Icc_right hb hx.1, hx.2⟩

end SettingLimit

lemma FlatTide.smul {v : E} (h : FlatTide g x v) {c : ℝ} (hc : c ≠ 0) :
    FlatTide g x (c • v) := by
  intro w hw
  rw [bil_smul_left] at hw
  rw [Coord.riemannApply_linear1.map_smul, Coord.riemannApply_linear3.map_smul,
    h _ ((mul_eq_zero.mp hw).resolve_left hc), smul_zero, smul_zero]

def pathState (p : ℝ → E) (t : ℝ) : Slope.Z := (sp (p t), sp (deriv p t))

def NullFlat (g : Lor M) (t : ℝ) (z : Slope.Z) : Prop :=
  Slope.b g.mat t z = 0 ∧ FlatTide g (Slope.pos t z) (Slope.vec z)

namespace Tested

variable (H : Tested g p s u N) {r : ℝ}
include H

local notation "I" => Icc (0:ℝ) 1
local notation "γ" => arc g N (p s) (p u)
local notation "P" => g.log N (p s) (p u)
local notation "v" => fun r => Tangent.vec (g.flow N P r)

lemma causal : g.Causal N (p s) (p u) :=
  H.path.causal.causal H.lt.le H.inside

lemma inj : InjOn p (Icc s u) :=
  (show LeftInvOn slice p (Icc s u) from fun _ ht => H.path.slice_eq _ ht).injOn

lemma lives (hr : r ∈ I) : g.Lives N P r :=
  arc_lives H.normal H.causal.left_mem H.causal.right_mem hr

lemma geo [GeoCore] : Slope.Geo g.mat γ v I := by
  intro r hr
  have hg := H.normal.toRegular
  have hl := H.lives hr
  have hd := deriv_flow hg hl
  exact ⟨hg.isMetricAt_flat hl.pos_mem, hd.1.hasDerivWithinAt, hd.2.hasDerivWithinAt⟩

lemma on_arc [GeoCore] [NormalAPI] (ht : t ∈ Ioo s u) :
    ∃ r ∈ Ioo (0:ℝ) 1, γ r = p t := by
  have h := H.path.causal
  have hs : Icc s t ⊆ Icc s u := Icc_subset_Icc_right ht.2.le
  have hu : Icc t u ⊆ Icc s u := Icc_subset_Icc_left ht.1.le
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨k, hk, he⟩ := H.normal.log_collinear
    ((h.mono hs).causal ht.1.le (H.inside.mono_left hs))
    ((h.mono hu).causal ht.2.le (H.inside.mono_left hu))
    (fun hn => ((H.normal.world_neg_iff H.causal).mpr hn).ne H.world_zero)
    (H.inj.ne (left_mem_Icc.mpr H.lt.le) ht' ht.1.ne)
  have hkp := zero_lt_one.trans_le hk
  have hp := inv_pos.mpr hkp
  have hl := inv_le_one_of_one_le₀ hk
  have he' : k⁻¹ • P = g.log N (p s) (p t) :=
    Tangent.ext rfl (by change k⁻¹ • (P).vec = _; rw [he, inv_smul_smul₀ hkp.ne'])
  have eq : γ k⁻¹ = p t := by
    rw [arc, ← (H.lives ⟨hp.le, hl⟩).exp_smul H.normal.toRegular, he']
    exact H.normal.exp_log H.causal.left_mem (H.inside ht')
  refine ⟨_, ⟨hp, hl.lt_of_ne ?_⟩, eq⟩
  intro e
  rw [e, arc_one H.normal H.causal.left_mem H.causal.right_mem] at eq
  exact H.inj.ne (right_mem_Icc.mpr H.lt.le) ht' ht.2.ne' eq

variable [GeoAPI] [NormalAPI]

lemma vel (hr : r ∈ I) : 0 < v r 0 := by
  have hg := H.normal.toRegular
  have hl := H.lives hr
  have hc := H.causal
  have hn := log_ne_zero H.normal hc.left_mem hc.right_mem
    (H.inj.ne (left_mem_Icc.mpr H.lt.le) (right_mem_Icc.mpr H.lt.le) H.lt.ne)
  have ht := temporalAt_proj_iff.mp (H.time _ hl.pos_mem)
  have hp := (H.normal.causal_iff hc.left_mem hc.right_mem).mp hc
  simpa using ht _ (hl.isCausal hg hp) (hl.flow_vec_ne_zero hg hn)

variable [Slope.GeoAPI]
local notation "Z" => Slope.state (γ 0) (v 0)
local notation "phase" => Slope.flow g.mat s Z

lemma projected (ht : t ∈ Ioo s u) :
    Slope.Lives g.mat s Z t ∧ Slope.pos t (phase t) = p t ∧ NullFlat g t (phase t) := by
  obtain ⟨r, hr, eq⟩ := H.on_arc ht
  have hr' := Ioo_subset_Icc_self hr
  have sub : uIcc 0 r ⊆ I := by simpa only [uIcc_of_le hr.1.le] using Icc_subset_Icc_right hr.2.le
  have test := H.geo.toSlope sub (fun _ hx => H.vel (sub hx))
  have e0 : γ 0 0 = s := by rw [arc_zero]; exact H.path.slice_eq _ (left_mem_Icc.mpr H.lt.le)
  have er : γ r 0 = t := by rw [eq]; exact H.path.slice_eq _ (Ioo_subset_Icc_self ht)
  rw [e0, er] at test
  have pos : Slope.pos t (phase t) = γ r := by rw [test.2.1, ← er, Slope.pos_state]
  have vec : Slope.vec (phase t) = (v r 0)⁻¹ • v r := by
    rw [test.2.1, Slope.vec_state _ (H.vel hr').ne']
  refine ⟨test.1, pos.trans eq, ?_⟩
  rw [NullFlat, Slope.b, pos, vec]
  refine ⟨?_, (H.tide _ hr).smul (inv_ne_zero (H.vel hr').ne')⟩
  have null : bil (g.mat (γ r)) (v r) (v r) = 0 := by
    change g.normSq (g.flow N P r) = _
    rw [(H.lives hr').normSq_flow H.normal.toRegular]
    have h := H.world_zero
    unfold world at h
    rarith [h]
  rw [bil_smul_left, bil_smul_right, null, mul_zero, mul_zero, neg_zero]

variable [Slope.API]

lemma phase_eq (ht : t ∈ Ioo s u) : pathState p t = phase t := by
  have hp : p =ᶠ[𝓝 t] fun r => Slope.pos r (phase r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using (H.projected hr).2.1.symm
  rw [pathState, hp.deriv_eq, (H.projected ht).1.deriv_pos.deriv, hp.self_of_nhds]
  simp only [Slope.pos, Slope.vec, sp_tx, Prod.mk.eta]

lemma solution (ht : t ∈ Ioo s u) :
    (t, pathState p t) ∈ (Slope.evol g.mat).domain ∧
    HasDerivAt (pathState p) (Slope.rhs g.mat (t, pathState p t)) t ∧
    NullFlat g t (pathState p t) := by
  rw [H.phase_eq ht]
  obtain ⟨hl, -, h⟩ := H.projected ht
  have hg := Slope.evol_good g.mat
  have sol := hg.sol_flow s Z t hl
  refine ⟨sol.1, (sol.2.hasDerivAt ((hg.isOpen_life _ _).mem_nhds hl)).congr_of_eventuallyEq ?_, h⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using H.phase_eq hr

end Tested

def BadRay (g : Lor M) : Prop :=
  ∃ z, Slope.b g.mat 0 z = 0 ∧ (∀ t ≥ 0, Slope.Stays g.mat 0 z t disk) ∧
    ∀ t ≥ 0, NullFlat g t (Slope.flow g.mat 0 z t)

namespace SettingLimit

variable {l : Ultrafilter ι} {w : ι → Window} (H : SettingLimit l G g U a w)
  [GeoAPI] [GeoConvergenceAPI] [PathTheory] [NormalAPI] [CurvatureAPI] [SecondAPI]
  [Slope.GeoAPI] [Slope.API]

include H in
theorem badRay : BadRay g := by
  let z := pathState H.ray
  have sol (t) (ht : a < t) : (t, z t) ∈ (Slope.evol g.mat).domain ∧
      HasDerivAt z (Slope.rhs g.mat (t, z t)) t ∧ NullFlat g t (z t) := by
    obtain ⟨s, u, N, ht, h⟩ := H.exists_test ht
    exact h.solution ht
  have hsol : (Slope.evol g.mat).Sol z (Ioi a) :=
    fun t ht => ⟨(sol t ht).1, (sol t ht).2.1.hasDerivWithinAt⟩
  have hg := Slope.evol_good g.mat
  have eq (t) (ht : a < t) : Slope.flow g.mat 0 (z 0) t = z t :=
    hg.eq_of_sol isPreconnected_Ioi hsol H.past ht
  refine ⟨z 0, (sol 0 H.past).2.2.1, ?_, ?_⟩
  · intro t ht
    refine ⟨hg.lives_of_sol isPreconnected_Ioi hsol H.past (H.past.trans_le ht), ?_⟩
    rw [uIcc_of_le ht]
    intro r hr
    rw [eq r (H.past.trans_le hr.1)]
    exact (H.ray_tube (H.past.trans_le hr.1)).2
  · intro t ht
    rw [eq t (H.past.trans_le ht)]
    exact (sol t (H.past.trans_le ht)).2.2

end SettingLimit

/-- Quantitative consequence: some constraints on the parameters,
uniform in a tail, prevent spanning. -/
structure Blocker where
  height : ℝ
  cones : Set (Cone 4)
  velocities : Set E
  lengths : Set ℝ
  height_pos : 0 < height
  cones_mem : cones ∈ 𝓝 mink
  velocities_mem : velocities ∈ 𝓝 axis
  lengths_mem : lengths ∈ 𝓝 0

def Blocker.Prevents (B : Blocker) (g : Lor M) (a : ℝ) : Prop :=
  ∀ w : Window, B.height ≤ w.b → w.c ∈ B.cones → w.d ∈ B.cones →
    w.v ∈ B.velocities → w.δ ∈ B.lengths → ¬w.Spans g a

theorem Setting.blocker
    [GeoAPI] [GeoConvergenceAPI] [PathTheory] [NormalAPI] [CurvatureAPI] [SecondAPI]
    [Slope.GeoAPI] [Slope.API]
    {l : Filter ι} (H : Setting l G g U a) (hn : ¬ BadRay g) :
    ∃ B : Blocker, ∀ᶠ i in l, B.Prevents (G i) a := by
  let f (w : Window) := (w.b, w.c, w.d, w.v, w.δ)
  let k := comap f (atTop ×ˢ (𝓝 mink ×ˢ (𝓝 mink ×ˢ (𝓝 axis ×ˢ 𝓝 0))))
  have he : ∀ᶠ z in l ×ˢ k, ¬ z.2.Spans (G z.1) a := by
    by_contra he
    have hf : ∃ᶠ z in l ×ˢ k, z.2.Spans (G z.1) a := he
    have := frequently_iff_neBot.mp hf
    let u := Ultrafilter.of (l ×ˢ k ⊓ 𝓟 {z | z.2.Spans (G z.1) a})
    have hu : (u : Filter _) ≤ l ×ˢ k := (Ultrafilter.of_le _).trans inf_le_left
    have h := tendsto_comap_iff.mp (tendsto_snd.mono_left hu)
    apply hn
    apply SettingLimit.badRay (l := u) (w := Prod.snd) (G := G ∘ Prod.fst) (U := U) (a := a)
    exact ⟨H.reindex (tendsto_fst.mono_left hu), Ultrafilter.of_le _
      (mem_inf_of_right (mem_principal_self _)),
      h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd.fst, h.snd.snd.snd.snd⟩
  obtain ⟨P, hp, _, ⟨_, h, h₀⟩, hq⟩ := eventually_prod_iff.mp he
  obtain ⟨_, hb, _, h, h₁⟩ := mem_prod_iff.mp h
  obtain ⟨_, hc, _, h, h₂⟩ := mem_prod_iff.mp h
  obtain ⟨_, hd, _, h, h₃⟩ := mem_prod_iff.mp h
  obtain ⟨_, hv, _, hl, h₄⟩ := mem_prod_iff.mp h
  obtain ⟨r, hr⟩ := mem_atTop_sets.mp hb
  refine ⟨⟨max 1 r, _, _, _, lt_max_of_lt_left zero_lt_one, inter_mem hc hd, hv, hl⟩, ?_⟩
  filter_upwards [hp] with i hi w hb hc hd hv hl
  exact hq hi (h₀ (h₁ ⟨hr _ ((le_max_right ..).trans hb), h₂ ⟨hc.1, h₃ ⟨hd.2, h₄ ⟨hv, hl⟩⟩⟩⟩))

/-! ## Backward continuation -/

private lemma lt_left [PathTheory] (hg : g.GoodOn U)
    {J} (hp : g.CausalOn p J) (hi : InjOn p J)
    (ht : J ∈ 𝓝 t) (hm : U ∈ 𝓝 (p t)) {τ} (hτ : g.TemporalAt τ (p t)) :
    ∀ᶠ r in 𝓝[<] t, τ (p r) < τ (p t) := by
  let V := U ∩ {x | g.TemporalAt τ x}
  have hv : V ∈ 𝓝 (p t) := by
    have h := hτ.eventually hg (mem_of_mem_nhds hm)
    rw [nhdsWithin_eq_nhds.mpr hm] at h
    exact inter_mem hm h
  obtain ⟨l, r, ht', h⟩ := around (inter_mem ht (hp.continuousOn.continuousAt ht hv))
  filter_upwards [Ico_mem_nhdsLT ht'.1] with s hs
  have sub := (Icc_subset_Icc hs.1 ht'.2.le).trans h
  have j := sub.trans inter_subset_left
  have hc := (hp.mono j).causal hs.2.le (fun _ hu => (sub hu).2)
  exact hc.temporal_lt (hg.mono inter_subset_left) (fun _ hx => hx.2)
    (hi.ne (j (left_mem_Icc.mpr hs.2.le)) (mem_of_mem_nhds ht) hs.2.ne)

lemma Outflow.left [PathTheory] (h : Outflow g (tube a b)) (hg : g.GoodOn U)
    {J} (hp : g.CausalOn p J) (hi : InjOn p J)
    (ht : J ∈ 𝓝 t) (hm : U ∈ 𝓝 (p t))
    (hx : p t ∈ tube a b) (hlt : a < slice (p t)) :
    ∀ᶠ r in 𝓝[<] t, p r ∈ tube a b := by
  have hs := lt_left hg hp hi ht hm (h.time _ hx)
  have hc := (hp.continuousOn.continuousAt ht).continuousWithinAt (s := Iio t)
  have hd : ∀ᶠ r in 𝓝[<] t, rad (sp (p r)) ≤ rim := by
    rcases (show rad (sp (p t)) ≤ rim from hx.2).lt_or_eq with hr | hr
    · exact hc.eventually ((continuous_rad.comp cont_sp).continuousAt (ge_mem_nhds hr))
    · filter_upwards [hs, lt_left hg hp hi ht hm (h.out _ hx hr)]
        with r hr hw using (rim_lt hr hw.le hx.2).le
  filter_upwards [hs, hd, hc.eventually (continuous_slice.continuousAt (le_mem_nhds hlt))]
    with r hr hd hl using ⟨⟨hl, hr.le.trans hx.1.2⟩, hd⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma left_induction {J : Set ℝ} (hc : IsClosed (J ∩ Icc a b))
    (hb : b ∈ J) (h : ∀ t ∈ Ioc a b, Icc t b ⊆ J → J ∈ 𝓝[<] t) :
    Icc a b ⊆ J := by
  have e (s t : ℝ) : (@Icc ℝᵒᵈ _ s t : Set ℝ) = Icc t s :=
    Set.ext (fun _ => and_comm)
  rw [← e] at hc ⊢
  refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    (α := ℝᵒᵈ) hc hb (fun t ht hs => h t ⟨ht.2, ht.1⟩ ?_)
  rwa [← e]

private lemma invert {f : ℝ → ℝ} (hf : ContinuousOn f (Icc s t))
    (hi : StrictMonoOn f (Icc s t)) (hst : s ≤ t) :
    ∃ r, MapsTo r (Icc (f s) (f t)) (Icc s t) ∧ LeftInvOn f r (Icc (f s) (f t)) ∧
      StrictMonoOn r (Icc (f s) (f t)) ∧ ContinuousOn r (Icc (f s) (f t)) := by
  let r := Function.invFunOn f (Icc s t)
  have hr {x} (hx : x ∈ Icc (f s) (f t)) : r x ∈ Icc s t ∧ f (r x) = x :=
    Function.invFunOn_pos (intermediate_value_Icc hst hf hx)
  refine ⟨r, fun _ hx => (hr hx).1, fun _ hx => (hr hx).2, ?_, ?_⟩
  · intro x hx y hy hlt
    rwa [← hi.lt_iff_lt (hr hx).1 (hr hy).1, (hr hx).2, (hr hy).2]
  · rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨_, ((isCompact_Icc.inter_right hC).image_of_continuousOn
      (hf.mono inter_subset_left)).isClosed, Set.ext fun x => and_congr_left ?_⟩
    intro hx
    refine ⟨fun h => ⟨_, ⟨(hr hx).1, h⟩, (hr hx).2⟩, ?_⟩
    rintro ⟨y, ⟨hy, hyc⟩, e⟩
    change r x ∈ C
    rwa [hi.injOn (hr hx).1 hy ((hr hx).2.trans e.symm)]

structure Launch (w : View) (B : Blocker) (g : Lor M) (a b : ℝ) : Prop
    extends w.Good g where
  sub : tube a b ⊆ w.O
  prevents : B.Prevents g a
  outflow : Outflow g (tube a b)
  above : B.height ≤ b
  outer_mem : w.c ∈ B.cones
  inner_mem : w.d ∈ B.cones
  start : 0 ∈ w.e.target
  start_mem : w.e.symm 0 ∈ tube a b
  top : slice (w.e.symm 0) = b

namespace Launch

variable {w : View} {B : Blocker} (H : Launch w B g a b)

def gate (w : View) (a b : ℝ) : Set E := w.e.target ∩ w.e.symm ⁻¹' tube a b

include H in
lemma closed {q : ℝ → E} (hq : Continuous q) (m : MapsTo q (Icc s t) box) :
    IsClosed (q ⁻¹' gate w a b ∩ Icc s t) := by
  have h := H.toOverlap.symm.compact m.image_subset H.sub
    (isCompact_Icc.image hq) tube_compact
  have eq : q ⁻¹' gate w a b ∩ Icc s t =
      q ⁻¹' (w.e.symm.source ∩ (q '' Icc s t ∩ w.e.symm ⁻¹' tube a b)) ∩ Icc s t :=
    Set.ext fun _ => and_congr_left fun hr =>
      and_congr_right fun _ => (and_iff_right (mem_image_of_mem q hr)).symm
  rw [eq]
  exact (h.isClosed.preimage hq).inter isClosed_Icc

variable [PathTheory]

include H in
/-- With spanning blocked, each allowed backward shot **must** lift
in the tube. Otherwise arguing by backward continuation, the lift
would have had to pass through the bottom; that would give spanning. -/
theorem through (hg : g.GoodOn U) (ho : IsOpen U) (sub : tube a b ⊆ U)
    {δ : ℝ} (hd : δ ∈ B.lengths) (hd' : 0 < δ) {v : E}
    (hv : v ∈ B.velocities) (ht : w.d.time v) (hb : -δ • v ∈ box) :
    -δ • v ∈ gate w a b := by
  let q (r : ℝ) := r • v
  let J := q ⁻¹' w.e.target
  let p := w.e.symm ∘ q
  have hq : Continuous q := by unfold q; fun_prop
  have hz : q 0 = 0 := zero_smul ..
  have hi : InjOn p J :=
    w.e.symm.injOn.comp
      ((smul_left_injective ℝ (show v ≠ 0 by
        rintro rfl; exact H.inner_good.not_time_zero ht)).injOn) (fun _ => id)
  have hp : g.CausalOn p J := by
    have dq (r) : HasDerivAt q v r := by
      simpa using (hasDerivAt_id' r).smul_const v


    refine H.toOverlap.symm.iso.map_causalOn (fun _ => id)
      (.of_deriv (fun _ _ => (dq _).differentiableAt) ?_)
    intro r hr
    rw [(dq r).deriv]
    exact (H.inner _ (H.target hr)).causal (H.inner_good.causal_of_time ht)
  have hbox : MapsTo q (Icc (-δ) 0) box := by
    have hc : Convex ℝ (q ⁻¹' box) :=
      box_convex.linear_preimage (LinearMap.toSpanSingleton ℝ E v)
    exact hc.ordConnected.out hb (show q 0 ∈ box from hz ▸ box_zero)
  have start : q 0 ∈ gate w a b := by rw [hz]; exact ⟨H.start, H.start_mem⟩
  refine left_induction (H.closed hq hbox) start ?_
    (left_mem_Icc.mpr (neg_nonpos.mpr hd'.le))
  intro t ht' hm
  have mem : Icc t 0 ⊆ J := fun _ hr => (hm hr).1
  have tube_mem : MapsTo p (Icc t 0) (tube a b) := fun _ hr => (hm hr).2
  have h0 := left_mem_Icc.mpr ht'.2
  have hx := tube_mem h0
  have hn : J ∈ 𝓝 t := (w.e.open_target.preimage hq).mem_nhds (mem h0)
  suffices hlt : a < slice (p t) by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn,
      H.outflow.left hg hp hi hn (ho.mem_nhds (sub hx)) hx hlt]
      with r hr h using ⟨hr, h⟩
  apply lt_of_le_of_ne hx.1.1
  intro e
  have mono : StrictMonoOn (slice ∘ p) (Icc t 0) := by
    intro r hr s hs hrs
    have rs := Icc_subset_Icc hr.1 hs.2
    have hc := (hp.mono (rs.trans mem)).causal hrs.le (tube_mem.mono_left rs)
    exact hc.temporal_lt (hg.mono sub) H.outflow.time (hi.ne (mem hr) (mem hs) hrs.ne)
  have inv := invert (continuous_slice.comp_continuousOn (hp.mono mem).continuousOn)
    mono ht'.2
  have e' : slice (p 0) = b := by simp only [p, Function.comp_apply, hz]; exact H.top
  rw [Function.comp_apply, ← e, Function.comp_apply, e'] at inv
  obtain ⟨r, m, hr, hi, hc⟩ := inv
  apply H.prevents ⟨w, b, v, δ, p ∘ r, r⟩ H.above H.outer_mem H.inner_mem hv hd
  exact {
    toGood := H.toGood
    causal := hp.reparam (m.mono_right mem) hc hi.monotoneOn
    slice_eq _ hs := hr hs
    disk_mem _ hs := (tube_mem (m hs)).2
    sub := H.sub
    inside := fun _ hs => w.e.symm.mapsTo (mem (m hs))
    line _ hs := w.e.right_inv (mem (m hs))
    direction := ht
    mono := hi
    cont := hc
    short _ hs := abs_le.mpr ⟨ht'.1.le.trans (m hs).1, (m hs).2.trans hd'.le⟩
  }

end Launch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip
