module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasConstruct
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Spacetime regularity and time orientation

`S.Regular k` uses an orientation field `S.τ` that need not itself be
continuous. Local consistency of orientation is tested in charts:
there is a common future timelike vector near any coordinate point. This
makes the timelike relation open, and the future relation closed,
in chart components / on the tangent bundle (when the atlas is at
least C², as needed for `tan`).

Key step in coordinates: `τ x` itself selects the same orientation
as `τ y` at nearby `y` by testing on such a common vector.
Use openness in one chart to transfer orientation consistency to
other charts (`orient_transfer`). Applications include checking
regularity locally, and existence of temporal charts.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

variable {S : ST} {k m i : ℕ∞} {p : S} {c : Chart 4 S}
  {G : X 4 → Mat 4} {τ : X 4 → X 4}
  {x : X 4} {s : Set (X 4)} {D : Set S}

theorem Regular.of_le (hs : S.Regular k) (h : i ≤ k) : S.Regular i := /-impl-/
  ⟨hs.good.of_le (add_le_add_left h 1), hs.oriented, hs.metric.of_le h, hs.orient⟩

theorem Regular.isMetric (hs : S.Regular m) (hp : p ∈ S.pts) : (S.g p).IsMetric := /-impl-/
  (hs.oriented _ hp).isMetric

theorem Regular.lorentz (hs : S.Regular m) (hp : p ∈ S.pts) : IsLorentz (S.g p) := /-impl-/
  (hs.oriented _ hp).lorentz

theorem Regular.det (hs : S.Regular m) (hp : p ∈ S.pts) : (S.g p).det ≠ 0 := /-impl-/
  (hs.isMetric hp).det

theorem Regular.goodMetric (hs : S.Regular k) : S.GoodMetric k S.g := /-impl-/
  ⟨hs.good, hs.metric, fun _ hp => hs.isMetric hp⟩

/-! ## Coordinate spacetimes -/

theorem regular_coord_iff : (coord s G τ).Regular k ↔
    Thick s ∧ (∀ x ∈ s, Oriented (G x) (τ x)) ∧ CNear k G s ∧
    ∀ x ∈ s, ∃ v, ∀ᶠ y in 𝓝[s] x, StableAttractors.Timelike (G y) (τ y) v := /-impl-/ by
  constructor
  · intro h
    refine ⟨(h.good.valid Atlas.euclid_mem).thick, h.oriented,
      Atlas.metric_euclid.mp h.metric, ?_⟩
    simpa [coord] using h.orient _ Atlas.euclid_mem
  · rintro ⟨hs, ho, hG, h⟩
    refine ⟨Atlas.good_euclid hs, ho, Atlas.metric_euclid.mpr hG, ?_⟩
    rintro _ rfl
    simpa [coord] using h

/-- Simple regularity criterion in coordinates (oriented pointwise,
regular metric components and continuous orientation covector
on a thick domain). -/
theorem regular_coord_of_near (hs : Thick s) (hG : CNear k G s)
    (ho : ∀ x ∈ s, Oriented (G x) (τ x)) (ht : ContinuousOn τ s) :
    (coord s G τ).Regular k := /-impl-/ by
  refine regular_coord_iff.mpr ⟨hs, ho, hG, fun x hx => ?_⟩
  have hv := (ho _ hx).timelike_dual
  exact ⟨_, ((hG.continuousOn _ hx).tendsto.prodMk_nhds
    ((ht _ hx).tendsto.prodMk_nhds tendsto_const_nhds)).eventually hv.eventually⟩

theorem regular_coord (hs : Thick s) (hG : ∀ x ∈ s, MetricAt k G x)
    (ho : ∀ x ∈ s, Oriented (G x) (τ x)) (ht : ContinuousOn τ s) :
    (coord s G τ).Regular k := /-impl-/
  regular_coord_of_near hs (COn.cNear fun x hx => (hG x hx).reg) ho ht

theorem regular_coord_temporal (hs : Thick s) (hG : ∀ x ∈ s, TemporalAt k G x) :
    (coord s G).Regular k := /-impl-/
  regular_coord hs (fun _ hx => (hG _ hx).metricAt)
    (fun _ hx => (hG _ hx).temporal) continuousOn_const

namespace Regular

section coord
variable (hs : (ST.coord s G τ).Regular k)
include hs

theorem thick : Thick s := /-impl-/
  (regular_coord_iff.mp hs).1

theorem near : CNear k G s := /-impl-/
  (regular_coord_iff.mp hs).2.2.1

theorem exists_timelike_coord (hx : x ∈ s) :
    ∃ v, ∀ᶠ y in 𝓝[s] x, StableAttractors.Timelike (G y) (τ y) v := /-impl-/
  (regular_coord_iff.mp hs).2.2.2 x hx

-- begin internal

omit hs in
private theorem eventually_self (ho : ∀ y ∈ s, Oriented (G y) (τ y))
    (hg : ContinuousWithinAt G s x) (hx : x ∈ s)
    (h : ∃ v, ∀ᶠ y in 𝓝[s] x, StableAttractors.Timelike (G y) (τ y) v) :
    ∀ᶠ y in 𝓝[s] x, StableAttractors.IsTime (G y) (τ y) (τ x) := by
  obtain ⟨v, hv⟩ := h
  filter_upwards [self_mem_nhdsWithin, hv,
    (hg.tendsto.prodMk_nhds tendsto_const_nhds).eventually (ho x hx).eventually]
    with y hy hy' hy''
  exact (ho y hy).isTime_of_pos (hy'' (ho y hy).lorentz.symm)
    hy'.future (hv.self_of_nhdsWithin hx).2

-- end internal

/-- In coordinates, the covector `τ x` is temporal near `x`. -/
theorem eventually_isTime_self (hx : x ∈ s) :
    ∀ᶠ y in 𝓝[s] x, StableAttractors.IsTime (G y) (τ y) (τ x) := /-impl-/
  eventually_self hs.oriented (hs.near.continuousOn _ hx) hx (hs.exists_timelike_coord hx)

variable {α : Type*} {l : Filter α} {v : X 4}
  {z w : α → X 4}

-- begin internal

omit hs in
private theorem eventually_vec (ho : ∀ y ∈ s, Oriented (G y) (τ y))
    (hg : ContinuousWithinAt G s x) (hx : x ∈ s)
    (h : ∃ v, ∀ᶠ y in 𝓝[s] x, StableAttractors.Timelike (G y) (τ y) v)
    (hv : StableAttractors.Timelike (G x) (τ x) v) (hz : Tendsto z l (𝓝[s] x)) (hw : Tendsto w l (𝓝 v)) :
    ∀ᶠ i in l, StableAttractors.Timelike (G (z i)) (τ (z i)) (w i) := by
  filter_upwards [hz self_mem_nhdsWithin, hz.eventually (eventually_self ho hg hx h),
    ((hg.tendsto.comp hz).prodMk_nhds (tendsto_const_nhds.prodMk_nhds hw)).eventually hv.eventually]
  exact fun _ a ht => ((ho _ a).timelike_iff ht).mpr

-- end internal

theorem timelike_coord (hx : x ∈ s) (hv : StableAttractors.Timelike (G x) (τ x) v)
    (hz : Tendsto z l (𝓝[s] x)) (hw : Tendsto w l (𝓝 v)) :
    ∀ᶠ i in l, StableAttractors.Timelike (G (z i)) (τ (z i)) (w i) := /-impl-/
  eventually_vec hs.oriented (hs.near.continuousOn _ hx) hx (hs.exists_timelike_coord hx)
    hv hz hw

theorem isTime_coord (hx : x ∈ s) (hv : StableAttractors.IsTime (G x) (τ x) v)
    (hz : Tendsto z l (𝓝[s] x)) (hw : Tendsto w l (𝓝 v)) :
    ∀ᶠ i in l, StableAttractors.IsTime (G (z i)) (τ (z i)) (w i) := /-impl-/ by
  have hg := (hs.near.continuousOn _ hx).tendsto.comp hz
  filter_upwards [hz self_mem_nhdsWithin, hz.eventually (hs.eventually_isTime_self hx),
    (hg.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hw)).eventually hv.eventually]
  exact fun _ a ht => ((hs.oriented _ a).time_iff ht).mpr

theorem future_coord (hx : x ∈ s) (hz : Tendsto z l (𝓝[s] x)) (hw : Tendsto w l (𝓝 v))
    (hv : ∃ᶠ i in l, StableAttractors.Future (G (z i)) (τ (z i)) (w i)) :
    StableAttractors.Future (G x) (τ x) v := /-impl-/ by
  have hg := (hs.near.continuousOn _ hx).tendsto.comp hz
  have h : ∃ᶠ i in l, StableAttractors.Future ((G ∘ z) i) (τ x) (w i) := by
    refine hv.mp ?_
    filter_upwards [hz self_mem_nhdsWithin, hz.eventually (hs.eventually_isTime_self hx)]
      with _ hi ht
    exact ((hs.oriented _ hi).future_iff ht).mp
  have := frequently_iff_neBot.mp h
  exact future_of_tendsto (hg.mono_left inf_le_left) tendsto_const_nhds (hw.mono_left inf_le_left)
    (mem_inf_of_right (mem_principal_self _))

end coord
end Regular

/-! ## Charts -/

section
variable (hc : c.Valid S.pts)
include hc

theorem oriented_chart_iff (hp : p ∈ c.dom) :
    Oriented (c.metric S.g (c.coord p)) (c.cov S.τ (c.coord p)) ↔
      Oriented (S.g p) (S.τ p) := /-impl-/ by
  rw [hc.metric_coord hp, hc.cov_coord hp]
  refine ⟨fun h => ?_, fun h => h.pull (hc.det_inv hp)⟩
  have := h.pull (hc.det _ hp)
  rwa [← Mat.pull_mm, ← Mat.mm_mv, ← Mat.tp_mm,
    Mat.inv_mm_self (hc.det _ hp), Mat.pull_one, Mat.tp_one, Mat.one_mv] at this

theorem future_chart (hp : p ∈ c.dom) (v) :
    StableAttractors.Future (c.metric S.g (c.coord p)) (c.cov S.τ (c.coord p))
      ((c.jac p).mv v) ↔ S.Future p v := /-impl-/ by
  rw [hc.metric_coord hp, hc.cov_coord hp, future_pull, Mat.inv_mv_mv (hc.det _ hp)]

theorem timelike_chart (hp : p ∈ c.dom) (v) :
    StableAttractors.Timelike (c.metric S.g (c.coord p)) (c.cov S.τ (c.coord p))
      ((c.jac p).mv v) ↔ S.Timelike p v := /-impl-/ by
  rw [hc.metric_coord hp, hc.cov_coord hp, timelike_pull, Mat.inv_mv_mv (hc.det _ hp)]

theorem lightlike_chart (hp : p ∈ c.dom) (v) :
    StableAttractors.Lightlike (c.metric S.g (c.coord p)) (c.cov S.τ (c.coord p))
      ((c.jac p).mv v) ↔ S.Lightlike p v := /-impl-/ by
  rw [hc.metric_coord hp, hc.cov_coord hp, lightlike_pull, Mat.inv_mv_mv (hc.det _ hp)]

theorem isTime_chart (hp : p ∈ c.dom) (v) :
    StableAttractors.IsTime (c.metric S.g (c.coord p)) (c.cov S.τ (c.coord p))
      ((c.jac p).inv.tp.mv v) ↔ S.IsTime p v := /-impl-/ by
  rw [hc.metric_coord hp, hc.cov_coord hp]
  exact isTime_pull (hc.det_inv hp)

end

theorem Regular.oriented_chart (hs : S.Regular m) (hc : c.Valid S.pts) (hx : x ∈ c.box) :
    Oriented (c.metric S.g x) (c.cov S.τ x) := /-impl-/
  (hs.oriented _ (hc.pt_mem hx)).pull (hc.det_inv (hc.inv_maps hx))

-- begin internal

/-- Transfer local consistency from `b` to `c`: given any timelike vector at `p`,
extend constantly in chart `c`; test timelike in `b`. -/
private theorem orient_transfer {b : Chart 4 S}
    (hc : c.Valid S.pts) (hb : b.Valid S.pts) (h : c.Compat b (k+1))
    (ho : ∀ q ∈ S.pts, Oriented (S.g q) (S.τ q))
    (hp : p ∈ c.dom) (hp' : p ∈ b.dom)
    (hg : CNearAt k (b.metric S.g) b.box (b.coord p))
    (ht : ∃ v, ∀ᶠ y in 𝓝[b.box] (b.coord p), (S.inChart b).Timelike y v) :
    ∃ v, ∀ᶠ y in 𝓝[c.box] (c.coord p), (S.inChart c).Timelike y v := by
  obtain ⟨u, hu⟩ : ∃ u, S.Timelike p u := ⟨_, (ho _ (hc.mem hp)).timelike_dual⟩
  have hn := (hc.transJac_near hb h hp hp').mv (cNearAt_const (c := (c.jac p).mv u))
  have hw := (hn.continuousWithinAt (hc.maps hp)).tendsto
  simp only [Chart.transJac, Mat.mm_mv, hc.left hp, Mat.inv_mv_mv (hc.det _ hp)] at hw
  have ev := Regular.eventually_vec
    (fun _ hx => (ho _ (hb.pt_mem hx)).pull (hb.det_inv (hb.inv_maps hx)))
    (hg.continuousWithinAt (hb.maps hp')) (hb.maps hp') ht ((timelike_chart hb hp' u).mpr hu)
    (hc.trans_tendsto hb hp hp') hw
  refine ⟨(c.jac p).mv u, ?_⟩
  filter_upwards [ev, hc.pt_tendsto' hp (hb.dom_mem hp')] with y hy hy'
  exact timelike_pull.mpr ((timelike_chart hb hy' _).mp hy)

-- end internal

/-- In a compatible chart we have a regular coordinate spacetime. -/
theorem Regular.chart (hs : S.Regular k) (hc : S.IsChart (k+1) c) :
    (S.inChart c).Regular k := /-impl-/ by
  refine regular_coord_iff.mpr ⟨hc.thick, fun _ hx => hs.oriented_chart hc.toValid hx,
    hs.metric.in_chart hs.good hc, hc.bij.forall.mpr fun p hp => ?_⟩
  obtain ⟨b, hb, hbp⟩ := hs.good.cover _ (hc.mem hp)
  have hB := hs.good.valid hb
  exact orient_transfer hc.toValid hB (hc.to_compat hb) hs.oriented hp hbp
    (hs.metric b hb _ (hB.maps hbp)) (hs.orient b hb _ (hB.maps hbp))

theorem Regular.chart_zero (hs : S.Regular m) (hc : S.IsChart i c) :
    (S.inChart c).Regular 0 := /-impl-/
  (hs.of_le bot_le).chart hc.one

theorem Regular.exists_timelike_chart (hs : S.Regular m) (hc : S.IsChart i c) (hx : x ∈ c.box) :
    ∃ v, ∀ᶠ y in 𝓝[c.box] x, StableAttractors.Timelike (c.metric S.g y) (c.cov S.τ y) v := /-impl-/
  (hs.chart_zero hc).exists_timelike_coord hx

/-! ## Cone continuity -/

section
variable {α : Type*} {l : Filter α} {v : X 4} {z : α → S} {w : α → X 4}

theorem Regular.timelike_chart (hs : S.Regular m) (hc : S.IsChart i c) (hp : p ∈ c.dom)
    (hv : S.Timelike p v) (hz : Tendsto z l (𝓝[S.pts] p))
    (hw : Tendsto (fun i => (c.jac (z i)).mv (w i)) l (𝓝 ((c.jac p).mv v))) :
    ∀ᶠ i in l, S.Timelike (z i) (w i) := /-impl-/ by
  filter_upwards [hz (hc.dom_mem hp), (hs.chart_zero hc).timelike_coord (hc.maps hp)
    ((ST.timelike_chart hc.toValid hp _).mpr hv) ((hc.coord_tendsto hp).comp hz) hw]
  exact fun _ hi => (ST.timelike_chart hc.toValid hi _).mp

theorem Regular.isTime_chart (hs : S.Regular m) (hc : S.IsChart i c) (hp : p ∈ c.dom)
    (hv : S.IsTime p v) (hz : Tendsto z l (𝓝[S.pts] p))
    (hw : Tendsto (fun i => (c.jac (z i)).inv.tp.mv (w i)) l
      (𝓝 ((c.jac p).inv.tp.mv v))) :
    ∀ᶠ i in l, S.IsTime (z i) (w i) := /-impl-/ by
  filter_upwards [hz (hc.dom_mem hp), (hs.chart_zero hc).isTime_coord (hc.maps hp)
    ((ST.isTime_chart hc.toValid hp _).mpr hv) ((hc.coord_tendsto hp).comp hz) hw]
  exact fun _ hi => (ST.isTime_chart hc.toValid hi _).mp

theorem Regular.future_chart (hs : S.Regular m) (hc : S.IsChart i c) (hp : p ∈ c.dom)
    (hz : Tendsto z l (𝓝[S.pts] p))
    (hw : Tendsto (fun i => (c.jac (z i)).mv (w i)) l (𝓝 ((c.jac p).mv v)))
    (hv : ∃ᶠ i in l, S.Future (z i) (w i)) :
    S.Future p v := /-impl-/ by
  rw [← ST.future_chart hc.toValid hp]
  refine (hs.chart_zero hc).future_coord (hc.maps hp) ((hc.coord_tendsto hp).comp hz) hw ?_
  exact (hv.and_eventually (hz (hc.dom_mem hp))).mono fun _ hi =>
    (ST.future_chart hc.toValid hi.2 _).mpr hi.1

end

theorem Regular.eventually_timelike (hs : S.Regular m) (hp : p ∈ S.pts) {v : S → X 4}
    (hv : S.Vector i v) (ht : S.Timelike p (v p)) :
    ∀ᶠ q in 𝓝[S.pts] p, S.Timelike q (v q) := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hs.good.cover _ hp
  have g := hs.good.isChart hc
  refine hs.timelike_chart g hp ht tendsto_id ?_
  exact (g.continuousWithinAt_iff hp).mpr ((hv c hc).continuousOn _ (g.maps hp))

theorem Regular.eventually_isTime (hs : S.Regular m) (hp : p ∈ S.pts) {v : S → X 4}
    (hv : S.Covector i v) (ht : S.IsTime p (v p)) :
    ∀ᶠ q in 𝓝[S.pts] p, S.IsTime q (v q) := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hs.good.cover _ hp
  have g := hs.good.isChart hc
  refine hs.isTime_chart g hp ht tendsto_id ?_
  exact (g.continuousWithinAt_iff hp).mpr ((hv c hc).continuousOn _ (g.maps hp))

section
variable {v : S.TanPt}

theorem Regular.timelike_tan (hs : S.Regular 1) (hv : v ∈ S.tan.pts)
    (ht : S.Timelike v.base v.vec) :
    ∀ᶠ w in 𝓝[S.tan.pts] v, S.Timelike w.base w.vec := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hs.good.exists_chart (Atlas.mem_tan.mp hv)
  have ⟨h₁, h₂⟩ := (Atlas.tendsto_tan_iff hs.good hc hp).mp
    (show Tendsto id (𝓝[S.tan.pts] v) (𝓝 v) from continuousWithinAt_id)
  exact hs.timelike_chart hc hp ht h₁ h₂

theorem Regular.future_tan (hs : S.Regular 1) (hv : v ∈ S.tan.pts)
    (ht : ∃ᶠ w in 𝓝[S.tan.pts] v, S.Future w.base w.vec) :
    S.Future v.base v.vec := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hs.good.exists_chart (Atlas.mem_tan.mp hv)
  have ⟨h₁, h₂⟩ := (Atlas.tendsto_tan_iff hs.good hc hp).mp
    (show Tendsto id (𝓝[S.tan.pts] v) (𝓝 v) from continuousWithinAt_id)
  exact hs.future_chart hc hp h₁ h₂ ht

end

/-! ## Checking regularity -/

/-- For regularity of the metric and orientation consistency, it suffices
to check in one compatible chart at each point. -/
theorem regular_of_local (hs : S.Good (k+1))
    (ho : ∀ p ∈ S.pts, Oriented (S.g p) (S.τ p))
    (h : ∀ p ∈ S.pts, ∃ c, S.IsChart (k+1) c ∧ p ∈ c.dom ∧
      CNearAt k (c.metric S.g) c.box (c.coord p) ∧
      ∃ v, ∀ᶠ y in 𝓝[c.box] (c.coord p), StableAttractors.Timelike (c.metric S.g y) (c.cov S.τ y) v) :
    S.Regular k := /-impl-/ by
  refine ⟨hs, ho, Atlas.metric_of_local hs ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc, hp, hg, -⟩ := h p hp
    exact ⟨c, hc, hp, hg⟩
  · intro c hc
    have g := hs.valid hc
    refine g.bij.forall.mpr fun p hp => ?_
    obtain ⟨b, hb, hpb, hg, ht⟩ := h _ (g.mem hp)
    exact orient_transfer g hb.toValid (hb.from_compat hc) ho hp hpb hg ht

theorem regular_of_charts (hs : S.Good (k+1))
    (h : ∀ p ∈ S.pts, ∃ c, S.IsChart (k+1) c ∧ p ∈ c.dom ∧ (S.inChart c).Regular k) :
    S.Regular k := /-impl-/ by
  apply regular_of_local hs
  · intro p hp
    obtain ⟨c, hc, hp, hr⟩ := h p hp
    exact (oriented_chart_iff hc.toValid hp).mp (hr.oriented _ (hc.maps hp))
  · intro p hp
    obtain ⟨c, hc, hp, hr⟩ := h p hp
    exact ⟨c, hc, hp, hr.near _ (hc.maps hp), hr.exists_timelike_coord (hc.maps hp)⟩

theorem regular_of_neighborhoods (hs : S.Good (k+1))
    (h : ∀ p ∈ S.pts, ∃ D ∈ 𝓝[S.pts] p, (S.sub D).Regular k) :
    S.Regular k := /-impl-/ by
  apply regular_of_local hs
  · intro p hp
    obtain ⟨D, hD, hr⟩ := h p hp
    exact hr.oriented _ ⟨hp, mem_of_mem_nhdsWithin hp hD⟩
  · intro p hp
    obtain ⟨D, hD, hr⟩ := h p hp
    obtain ⟨c, hc, hp⟩ := hs.cover p hp
    have g := hs.isChart hc
    have hm : (c.sub D).box ∈ 𝓝[c.box] (c.coord p) :=
      inter_mem self_mem_nhdsWithin (g.pt_tendsto' hp hD)
    have hx := mem_of_mem_nhdsWithin (g.maps hp) hm
    obtain ⟨v, hv⟩ := hr.orient _ (Atlas.sub_chart hc D) _ hx
    exact ⟨c, g, hp,
      (hr.metric _ (Atlas.sub_chart hc D) _ hx).mono_of_mem_nhdsWithin hm,
      v, hv.filter_mono (nhdsWithin_le_of_mem hm)⟩

theorem regular_of_covector (hs : S.Good (k+1)) (hg : S.Metric k S.g)
    (ho : ∀ p ∈ S.pts, Oriented (S.g p) (S.τ p))
    (ht : S.Covector i S.τ) : S.Regular k := /-impl-/ by
  apply regular_of_charts hs
  intro p hp
  obtain ⟨c, hc, hp⟩ := hs.cover p hp
  have g := hs.isChart hc
  refine ⟨c, g, hp, regular_coord_of_near g.thick (hg c hc) ?_ (ht c hc).continuousOn⟩
  exact fun _ hx => (ho _ (g.pt_mem hx)).pull (g.det_inv (g.inv_maps hx))

theorem Regular.sub (hs : S.Regular k) (hD : S.ThickSub D) :
    (S.sub D).Regular k := /-impl-/ by
  refine ⟨hs.good.sub hD, fun _ hp => hs.oriented _ hp.1, hs.metric.sub _, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ x hx
  obtain ⟨v, hv⟩ := hs.orient _ hc _ hx.1
  exact ⟨v, hv.filter_mono (nhdsWithin_mono _ inter_subset_left)⟩

/-! ## Reversal and equivalent orientation fields -/

theorem Regular.rev (hs : S.Regular k) : S.rev.Regular k := /-impl-/ by
  refine ⟨hs.good, fun _ hp => (hs.oriented _ hp).rev, hs.metric, ?_⟩
  intro c hc x hx
  obtain ⟨v, hv⟩ := hs.orient _ hc _ hx
  refine ⟨-v, hv.mono fun _ hy => ?_⟩
  simpa [Chart.cov, rev] using hy.neg

theorem rev_rev (S : ST) : S.rev.rev = S := /-impl-/ by
  simp [rev]

theorem future_rev {v} : S.rev.Future p v ↔ S.Future p (-v) := /-impl-/ by
  simp [Future, StableAttractors.Future]

theorem timelike_rev {v} : S.rev.Timelike p v ↔ S.Timelike p (-v) := /-impl-/ by
  simp [Timelike, StableAttractors.Timelike]

theorem lightlike_rev {v} : S.rev.Lightlike p v ↔ S.Lightlike p (-v) := /-impl-/ by
  simp [Lightlike, StableAttractors.Lightlike]

theorem isTime_rev {v} : S.rev.IsTime p v ↔ S.IsTime p (-v) := /-impl-/ by
  simp [IsTime, StableAttractors.IsTime, StableAttractors.Timelike]

/-- Includes replacing orientation field by any field of temporal covectors. -/
theorem Regular.congr (hs : S.Regular k) {g' : S → Mat 4} {τ' : S → X 4}
    (hg : EqOn g' S.g S.pts) (ht : ∀ p ∈ S.pts, S.IsTime p (τ' p)) :
    ({ S with g := g', τ := τ' }).Regular k := /-impl-/ by
  refine ⟨hs.good, ?_, hs.metric.congr hs.good hg, ?_⟩
  · intro p hp
    change Oriented (g' p) _
    rw [hg hp]
    exact (hs.oriented _ hp).oriented (ht _ hp)
  · intro c hc x hx
    have g := hs.good.valid hc
    obtain ⟨v, hv⟩ := hs.orient _ hc _ hx
    refine ⟨v, ?_⟩
    filter_upwards [hv, self_mem_nhdsWithin] with y ht' hy
    have hp := g.pt_mem hy
    refine timelike_pull.mpr ?_
    rw [hg hp]
    exact ((hs.oriented _ hp).timelike_iff (ht _ hp)).mp (timelike_pull.mp ht')

/-! ## Adapted charts -/

-- begin internal

private theorem frame_fwd {g : Mat 4} {τ : X 4} (h : Oriented g τ) :
    ∃ F, OrthoFrame (n := 3) g F ∧ StableAttractors.IsTime (g.pull F) (F.tp.mv τ) dtCov := by
  obtain ⟨F, hF⟩ := IsLorentz.exists_frame (n := 3) h.lorentz
  have ht : Temporal (n := 3) (g.pull F) := hF.symm ▸ temporal_mink _
  have ho := h.pull hF.det
  have hv := ht.timelike_dual
  rcases future_or_neg hv.future.1 (F.tp.mv τ) with h' | h'
  · exact ⟨F, hF, ho.isTime_of_pos ht h' hv.2⟩
  · refine ⟨-F, ?_⟩
    have he : g.pull (-F) = g.pull F := Mat.ext_bil (by simp)
    rw [OrthoFrame, he, Mat.tp_neg, Mat.neg_mv]
    exact ⟨hF, ho.rev.isTime_of_pos ht (by simpa only [neg_neg] using h'.neg) hv.2⟩

-- end internal

/-- Chart Minkowskian at the center, with temporal initial coordinate throughout. -/
theorem Regular.exists_mink_chart (hs : S.Regular k) (hp : p ∈ S.pts) :
    ∃ c, S.IsChart (k+1) c ∧ p ∈ c.dom ∧ c.coord p = 0 ∧
      c.metric S.g 0 = mink 3 ∧
      ∀ x ∈ c.box, StableAttractors.IsTime (c.metric S.g x) (c.cov S.τ x) dtCov := /-impl-/ by
  obtain ⟨F, hF, ht⟩ := frame_fwd (hs.oriented _ hp)
  have hd : F.inv.det ≠ 0 := by rw [Mat.det_inv]; exact inv_ne_zero hF.det
  obtain ⟨c, hc, hp, hz, hj⟩ := hs.good.exists_chart_jac (one_le_step k) hp hd
  have hx := hc.maps hp
  have hm : c.metric S.g 0 = mink 3 := by
    rw [← hz, hc.metric_coord hp, hj, Mat.inv_inv hF.det]; exact hF
  have ht' : (S.inChart c).IsTime (c.coord p) dtCov := by
    change StableAttractors.IsTime (c.metric _ _) (c.cov _ _) _
    rwa [hc.metric_coord hp, hc.cov_coord hp, hj, Mat.inv_inv hF.det]
  obtain ⟨u, ho, hx, hu⟩ := mem_nhdsWithin.mp
    ((hs.chart hc).isTime_coord hx ht' tendsto_id tendsto_const_nhds)
  exact ⟨_, hc.inner hs.good (relOpen_inter ho), ⟨hp, hx⟩, hz, hm,
    fun _ hy => hu ⟨hy.2, hy.1⟩⟩

theorem Regular.exists_temporal_chart (hs : S.Regular k) (hp : p ∈ S.pts) :
    ∃ c, S.IsChart (k+1) c ∧ p ∈ c.dom ∧
      ∀ x ∈ c.box, StableAttractors.IsTime (c.metric S.g x) (c.cov S.τ x) dtCov := /-impl-/ by
  obtain ⟨c, hc, hp, -, -, ht⟩ := hs.exists_mink_chart hp
  exact ⟨c, hc, hp, ht⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
