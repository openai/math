module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

-- internal

/-!
# Isometries

`Iso`, `IsoEmb`, `IsoAt` preserve orientation. They do *not* require
local surjectivity for manifolds with boundary.
See also the higher-order wrappers `Piece`, etc., in `Geo.Glue`.

For many first-order results it suffices to have even order 0 regularity on
each spacetime (metric continuous, atlas C¹), though then the identity
may not be a C² map. For the full isometry API use order 1 or higher.
This file: closure properties, cone calculations, lifting and inverses,
localization, and chart interface. For metric-only isometries on general
atlases see `Atlas.MetricIsoAt`; higher-order calculations also work in
that unoriented setting (`Geo.ST.Connection` etc.).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

theorem iso_det {d : ℕ} {g h A : Mat d}
    (hne : g.det ≠ 0) (he : h.pull A = g) : A.det ≠ 0 := /-impl-/ by
  intro ha
  exact hne (by simp [← he, ha])

namespace Atlas.MetricIsoAt

variable {d : ℕ} {M N : Atlas d} {k : ℕ∞} {p : M}
  {g : M → Mat d} {h : N → Mat d} {f : M → N}
  (hf : M.MetricIsoAt N g h f p)
include hf

theorem eq (hp : p ∈ M.pts) :
    (h (f p)).pull (M.diff N f p) = g p := /-impl-/
  hf.metric.self_of_nhdsWithin hp

theorem det (hM : M.GoodMetric k g) (hp : p ∈ M.pts) : (M.diff N f p).det ≠ 0 := /-impl-/
  iso_det (hM.isMetric _ hp).det (hf.eq hp)

theorem eventually (hM : M.Good 2) (hN : N.Good 2) (hp : p ∈ M.pts) :
    ∀ᶠ q in 𝓝[M.pts] p, M.MetricIsoAt N g h f q := /-impl-/
  ((hf.map.eventually hM hN hp).and (eventually_eventually_nhdsWithin.mpr hf.metric)).mono
    fun _ h => ⟨h.1, h.2⟩

end Atlas.MetricIsoAt

namespace ST
open Atlas.Extensions

variable {S T U : ST} {k m n l : ℕ∞}
  {p : S} {f f' : S → T} {g : T → U}
  {c : Chart 4 S} {b : Chart 4 T}
  {G H : X 4 → Mat 4} {τ : X 4 → X 4}
  {s : Set (X 4)} {D : Set S}

/-! ## Basic lemmas -/

theorem IsoEmb.map (hf : S.IsoEmb T f) : S.Map T.toAtlas 2 f := /-impl-/
  hf.emb.toMap

theorem IsoEmb.iso (hf : S.IsoEmb T f) : S.Iso T f := /-impl-/
  ⟨hf.map, hf.metric, hf.future⟩

theorem Iso.isoAt (hf : S.Iso T f) (hp : p ∈ S.pts) : S.IsoAt T f p := /-impl-/
  ⟨hf.map.mapAt hp, Set.EqOn.evWithin hf.metric,
    eventually_mem_nhdsWithin.mono hf.future⟩

theorem IsoEmb.isoAt (hf : S.IsoEmb T f) (hp : p ∈ S.pts) : S.IsoAt T f p := /-impl-/
  hf.iso.isoAt hp

theorem IsoAt.metricIsoAt (hf : S.IsoAt T f p) :
    S.MetricIsoAt T.toAtlas S.g T.g f p := /-impl-/
  ⟨hf.map, hf.metric⟩

theorem PreservesMetric.metricIsoAt (hf : S.PreservesMetric T f)
    (hm : S.Map T.toAtlas 2 f) (hp : p ∈ S.pts) :
    S.MetricIsoAt T.toAtlas S.g T.g f p := /-impl-/
  ⟨hm.mapAt hp, Set.EqOn.evWithin hf⟩

theorem iso_iff (hs : S.Regular m) :
    S.Iso T f ↔ ∀ p ∈ S.pts, S.IsoAt T f p := /-impl-/
  ⟨fun h _ hp => h.isoAt hp, fun h =>
    ⟨(Atlas.map_iff hs.good).mpr (fun p hp => (h p hp).map),
     fun _ hp => (h _ hp).metric.self_of_nhdsWithin hp,
     fun _ hp => (h _ hp).future.self_of_nhdsWithin hp⟩⟩

theorem Regular.isoEmb_id (hs : S.Regular 1) : S.IsoEmb S id := /-impl-/ by
  refine ⟨hs.good.embedding_id, fun _ hp => Atlas.pull_id hs.good hp _, ?_⟩
  intro p hp v
  rw [Atlas.diff_id hs.good hp, Mat.one_mv]
  exact id

theorem IsoAt.eventually (hf : S.IsoAt T f p) (hs : S.Regular 1) (ht : T.Regular 1)
    (hp : p ∈ S.pts) :
    ∀ᶠ q in 𝓝[S.pts] p, S.IsoAt T f q := /-impl-/ by
  filter_upwards [hf.metricIsoAt.eventually hs.good ht.good hp,
    eventually_eventually_nhdsWithin.mpr hf.future]
  exact fun _ h h' => ⟨h.map, h.metric, h'⟩

-- begin internal

private theorem one_two : (1 : ℕ∞) ≤ 2 := one_le_step 1

/-- Pointwise isometry condition for a candidate differential. -/
private structure Rigid (S T : ST) (p : S) (q : T) (A : Mat 4) : Prop where
  eq : (T.g q).pull A = S.g p
  future : ∀ v, S.Future p v → T.Future q (A.mv v)

private theorem isoAt_iff : S.IsoAt T f p ↔ S.MapAt T.toAtlas 2 f p ∧
    ∀ᶠ q in 𝓝[S.pts] p, Rigid S T q (f q) (S.diff T.toAtlas f q) :=
  ⟨fun h => ⟨h.map, (h.metric.and h.future).mono fun _ h => ⟨h.1, h.2⟩⟩,
    fun h => ⟨h.1, h.2.mono fun _ h => h.eq, h.2.mono fun _ h => h.future⟩⟩

private theorem ev_diff_comp (hg : T.MapAt U.toAtlas 2 g (f p)) (hf : S.MapAt T.toAtlas 2 f p)
    (hs : S.Regular m) (ht : T.Regular n) (hu : U.Regular l) (hp : p ∈ S.pts) :
    ∀ᶠ q in 𝓝[S.pts] p, S.diff U.toAtlas (g ∘ f) q =
      (T.diff U.toAtlas g (f q)).mm (S.diff T.toAtlas f q) := by
  filter_upwards [(hf.of_le one_two).eventually hs.good.one ht.good.one hp,
    hf.tendsto.eventually ((hg.of_le one_two).eventually ht.good.one hu.good.one (hf.mem_pts hp)),
    self_mem_nhdsWithin]
  exact fun _ hf hg hq => hg.diff_comp hf hs.good ht.good hu.good hq

-- end internal

theorem IsoAt.congr (hf : S.IsoAt T f p) (hs : S.Regular m) (hp : p ∈ S.pts)
    (e : f' =ᶠ[𝓝[S.pts] p] f) : S.IsoAt T f' p := /-impl-/ by
  refine isoAt_iff.mpr ⟨hf.map.congr hs.good hp e, ?_⟩
  filter_upwards [(isoAt_iff.mp hf).2, eventually_eventually_nhdsWithin.mpr e,
    e, self_mem_nhdsWithin] with q h he he' hq
  rwa [Atlas.diff_congr hs.good hq he, he']

theorem Iso.congr (hf : S.Iso T f) (hs : S.Regular m) (e : EqOn f' f S.pts) :
    S.Iso T f' := /-impl-/
  (iso_iff hs).mpr fun _ hp => (hf.isoAt hp).congr hs hp e.evWithin

theorem Iso.isoEmb (hf : S.Iso T f) (he : S.Embedding T.toAtlas 2 f) : S.IsoEmb T f := /-impl-/
  ⟨he, hf.metric, hf.future⟩

theorem IsoEmb.congr (hf : S.IsoEmb T f) (hs : S.Regular m) (e : EqOn f' f S.pts) :
    S.IsoEmb T f' := /-impl-/
  (hf.iso.congr hs e).isoEmb (hf.emb.congr hs.good e)

theorem IsoAt.comp (hg : T.IsoAt U g (f p)) (hf : S.IsoAt T f p)
    (hs : S.Regular m) (ht : T.Regular n) (hu : U.Regular l) (hp : p ∈ S.pts) :
    S.IsoAt U (g ∘ f) p := /-impl-/ by
  refine isoAt_iff.mpr ⟨hg.map.comp hf.map hs.good ht.good hu.good hp, ?_⟩
  filter_upwards [ev_diff_comp hg.map hf.map hs ht hu hp, (isoAt_iff.mp hf).2,
    hf.map.tendsto.eventually (isoAt_iff.mp hg).2] with q hd hf hg
  rw [hd, Function.comp_apply]
  exact ⟨by rw [Mat.pull_mm, hg.eq, hf.eq], fun _ hv => Mat.mm_mv .. ▸ hg.future _ (hf.future _ hv)⟩

theorem Iso.comp (hg : T.Iso U g) (hf : S.Iso T f)
    (hs : S.Regular m) (ht : T.Regular n) (hu : U.Regular l) :
    S.Iso U (g ∘ f) := /-impl-/
  (iso_iff hs).mpr fun _ hp => (hg.isoAt (hf.map.maps hp)).comp (hf.isoAt hp) hs ht hu hp

theorem IsoEmb.comp (hg : T.IsoEmb U g) (hf : S.IsoEmb T f)
    (hs : S.Regular m) (ht : T.Regular n) (hu : U.Regular l) :
    S.IsoEmb U (g ∘ f) := /-impl-/
  (hg.iso.comp hf.iso hs ht hu).isoEmb (hg.emb.comp hf.emb hs.good ht.good hu.good one_two)

-- begin internal

private theorem rev_future {q : T} {A : Mat 4}
    (h : ∀ v, S.Future p v → T.Future q (A.mv v)) (v) (hv : S.rev.Future p v) :
    T.rev.Future q (A.mv v) := by
  rw [future_rev, ← Mat.mv_neg]
  exact h _ (future_rev.mp hv)

-- end internal

theorem IsoAt.rev (hf : S.IsoAt T f p) : S.rev.IsoAt T.rev f p := /-impl-/
  ⟨hf.map, hf.metric, hf.future.mono fun _ h => rev_future h⟩

theorem Iso.rev (hf : S.Iso T f) : S.rev.Iso T.rev f := /-impl-/
  ⟨hf.map, hf.metric, fun _ hp => rev_future (hf.future _ hp)⟩

theorem IsoEmb.rev (hf : S.IsoEmb T f) : S.rev.IsoEmb T.rev f := /-impl-/
  hf.iso.rev.isoEmb hf.emb

/-! ## Differential -/

-- begin internal

namespace Rigid
variable {q : T} {A : Mat 4}
  (hs : Oriented (S.g p) (S.τ p)) (ht : Oriented (T.g q) (T.τ q))
include hs ht

private theorem time (h : Rigid S T p q A) : S.IsTime p (A.tp.mv (T.τ q)) := by
  have hd := iso_det hs.isMetric.det h.eq
  refine hs.isTime_iff.mpr fun v hv hn => ?_
  rw [dotProduct_comm, Mat.dot_tp_mv]
  exact ht.dot_pos (h.future v hv) fun e =>
    hn (Mat.mv_injective hd (e.trans A.mv_zero.symm))

private theorem iff (h : Rigid S T p q A) (v) :
    S.Future p v ↔ T.Future q (A.mv v) := by
  refine (hs.future_iff (h.time hs ht)).trans ?_
  rw [← h.eq, future_pull]

private theorem timelike_iff (h : Rigid S T p q A) (v) :
    S.Timelike p v ↔ T.Timelike q (A.mv v) := by
  refine (hs.timelike_iff (h.time hs ht)).trans ?_
  rw [← h.eq, timelike_pull]

end Rigid

-- end internal

namespace IsoAt

theorem eq (hf : S.IsoAt T f p) (hp : p ∈ S.pts) :
    (T.g (f p)).pull (S.diff T.toAtlas f p) = S.g p := /-impl-/
  hf.metricIsoAt.eq hp

theorem bil (hf : S.IsoAt T f p) (hp : p ∈ S.pts) (v w) :
    (T.g (f p)).bil ((S.diff T.toAtlas f p).mv v) ((S.diff T.toAtlas f p).mv w) =
      (S.g p).bil v w := /-impl-/ by
  rw [← hf.eq hp, Mat.pull_bil]

theorem det (hf : S.IsoAt T f p) (hs : S.Regular m) (hp : p ∈ S.pts) :
    (S.diff T.toAtlas f p).det ≠ 0 := /-impl-/
  hf.metricIsoAt.det hs.goodMetric hp

/-- Metric gradient of pulled scalar pushes forward to metric gradient. -/
theorem diff_grad (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n) (hp : p ∈ S.pts)
    {r : T → ℝ} (hr : T.FuncAt 1 r (f p)) :
    (S.diff T.toAtlas f p).mv ((S.g p).inv.mv (S.grad (r ∘ f) p)) =
      (T.g (f p)).inv.mv (T.grad r (f p)) := /-impl-/ by
  rw [hr.grad_comp (hf.map.of_le one_two) hs.good ht.good hp, ← hf.eq hp]
  exact Mat.mv_inv_pull_mv _ (hf.det hs hp) _

-- begin internal

private theorem rigid (hf : S.IsoAt T f p) (hp : p ∈ S.pts) :
    Rigid S T p (f p) (S.diff T.toAtlas f p) :=
  (isoAt_iff.mp hf).2.self_of_nhdsWithin hp

-- end internal

theorem time (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n) (hp : p ∈ S.pts) :
    S.IsTime p ((S.diff T.toAtlas f p).tp.mv (T.τ (f p))) := /-impl-/
  (hf.rigid hp).time (hs.oriented _ hp) (ht.oriented _ (hf.map.mem_pts hp))

theorem future_iff (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n) (hp : p ∈ S.pts) {v} :
    T.Future (f p) ((S.diff T.toAtlas f p).mv v) ↔ S.Future p v := /-impl-/
  ((hf.rigid hp).iff (hs.oriented _ hp) (ht.oriented _ (hf.map.mem_pts hp)) _).symm

theorem timelike_iff (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n) (hp : p ∈ S.pts)
    {v} :
    T.Timelike (f p) ((S.diff T.toAtlas f p).mv v) ↔ S.Timelike p v := /-impl-/
  ((hf.rigid hp).timelike_iff (hs.oriented _ hp) (ht.oriented _ (hf.map.mem_pts hp)) _).symm

theorem lightlike_iff (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n) (hp : p ∈ S.pts)
    {v} :
    T.Lightlike (f p) ((S.diff T.toAtlas f p).mv v) ↔ S.Lightlike p v := /-impl-/ by
  symm
  refine ((hs.oriented _ hp).lightlike_iff (hf.time hs ht hp)).trans ?_
  rw [← hf.eq hp, lightlike_pull]

theorem isTime_iff (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n) (hp : p ∈ S.pts) {v} :
    S.IsTime p ((S.diff T.toAtlas f p).tp.mv v) ↔ T.IsTime (f p) v := /-impl-/ by
  refine ((hs.oriented _ hp).time_iff (hf.time hs ht hp)).trans ?_
  rw [← hf.eq hp, isTime_pull (hf.det hs hp)]

end IsoAt

/-! ## Lifting through isometries -/

/-- A continuous map whose composition with an isometry is an isometry
is itself one (regularity follows by local inversion). -/
theorem IsoAt.of_comp (hg : T.IsoAt U g (f p))
    (hs : S.Regular m) (ht : T.Regular n) (hu : U.Regular l) (hp : p ∈ S.pts)
    (hf : Tendsto f (𝓝[S.pts] p) (𝓝[T.pts] (f p)))
    (h : S.IsoAt U (g ∘ f) p) :
    S.IsoAt T f p := /-impl-/ by
  have hm : ∀ᶠ q in 𝓝[S.pts] p, f q ∈ T.pts := hf self_mem_nhdsWithin
  have hf' := hg.map.mapAt_of_comp hs.good ht.good hu.good hp one_two
    (Mat.mv_injective (hg.det ht (hm.self_of_nhdsWithin hp))) hf h.map
  refine isoAt_iff.mpr ⟨hf', ?_⟩
  filter_upwards [hm, h.map.mem, ev_diff_comp hg.map hf' hs ht hu hp,
    hf.eventually (isoAt_iff.mp hg).2, (isoAt_iff.mp h).2]
    with q hq hq' hd hg h
  rw [hd] at h
  refine ⟨?_, fun v hv => (hg.iff (ht.oriented _ hq) (hu.oriented _ hq') _).mpr ?_⟩
  · rw [← hg.eq, ← Mat.pull_mm]
    exact h.eq
  · rw [← Mat.mm_mv]
    exact h.future _ hv

theorem IsoEmb.iso_of_comp (hg : T.IsoEmb U g)
    (hs : S.Regular m) (ht : T.Regular n) (hu : U.Regular l)
    (hf : MapsTo f S.pts T.pts) (h : S.Iso U (g ∘ f)) :
    S.Iso T f := /-impl-/
  (iso_iff hs).mpr fun _ hp => (hg.isoAt (hf hp)).of_comp hs ht hu hp
    (hg.emb.tendsto_of_comp (hf hp) hf.evWithin (h.map.cont _ hp)) (h.isoAt hp)

theorem IsoEmb.of_comp (hg : T.IsoEmb U g)
    (hs : S.Regular m) (ht : T.Regular n) (hu : U.Regular l)
    (hf : MapsTo f S.pts T.pts) (h : S.IsoEmb U (g ∘ f)) :
    S.IsoEmb T f := /-impl-/
  (hg.iso_of_comp hs ht hu hf h.iso).isoEmb
    (hg.emb.of_comp hs.good ht.good hu.good one_two hf h.emb)

theorem IsoAt.interior (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n)
    (hi : S.Interior p) :
    T.Interior (f p) := /-impl-/
  (hf.map.of_le one_two).interior hs.good ht.good hi (hf.det hs hi.1)

theorem IsoAt.onto (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n) (hi : S.Interior p) :
    𝓝[T.pts] (f p) ≤ Filter.map f (𝓝[S.pts] p) := /-impl-/
  (hf.map.of_le one_two).onto hs.good ht.good hi (hf.det hs hi.1)

theorem IsoAt.inverse (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular 1) (hp : p ∈ S.pts)
    {r : T → S} (hr : Tendsto r (𝓝[T.pts] (f p)) (𝓝[S.pts] p))
    (he : f ∘ r =ᶠ[𝓝[T.pts] (f p)] id) :
    T.IsoAt S r (f p) := /-impl-/ by
  have hq := hf.map.mem_pts hp
  have h : r (f p) = p := by
    by_contra hn
    exact (hr.eventually (eventually_ne_nhdsWithin (Ne.symm hn))).self_of_nhdsWithin hq rfl
  exact (show S.IsoAt T f (r (f p)) by rwa [h]).of_comp ht hs ht hq
    (by rwa [h]) ((ht.isoEmb_id.isoAt hq).congr ht hq he)

/-- Local inverse isometry in case the image fills a relative neighborhood
(e.g., at an interior point). -/
theorem IsoAt.exists_inverse (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular 1)
    (hp : p ∈ S.pts)
    (ho : 𝓝[T.pts] (f p) ≤ Filter.map f (𝓝[S.pts] p)) :
    ∃ r, T.IsoAt S r (f p) ∧
      r ∘ f =ᶠ[𝓝[S.pts] p] id ∧ f ∘ r =ᶠ[𝓝[T.pts] (f p)] id := /-impl-/ by
  obtain ⟨r, hr, he, he'⟩ := hf.map.exists_inverse hs.good ht.good hp one_two (hf.det hs hp) ho
  have h : r (f p) = p := he.self_of_nhdsWithin hp
  exact ⟨r, hf.inverse hs ht hp (by simpa only [h] using hr.tendsto) he', he, he'⟩

theorem IsoEmb.inverse (hf : S.IsoEmb T f) (hs : S.Regular m) (ht : T.Regular 1)
    {r : T → S} (ho : SurjOn f S.pts T.pts) (hr : LeftInvOn r f S.pts) :
    T.IsoEmb S r := /-impl-/
  hf.of_comp ht hs ht (hr.mapsTo ho) (ht.isoEmb_id.congr ht (hr.rightInvOn_image.mono ho).eqOn)

theorem Iso.isoEmb_of_open (hf : S.Iso T f) (hs : S.Regular m) (ht : T.Regular n)
    (ho : S.Open) (hi : InjOn f S.pts) :
    S.IsoEmb T f := /-impl-/
  hf.isoEmb (hf.map.embedding_of_open hs.good ht.good one_two ho hi
    fun _ hp => (hf.isoAt hp).det hs hp)

theorem Iso.relOpen (hf : S.Iso T f) (hs : S.Regular m) (ht : T.Regular n) (ho : S.Open) :
    RelOpen T.pts (f '' S.pts) := /-impl-/
  hf.map.relOpen_of_onto fun _ hp => (hf.isoAt hp).onto hs ht (ho.interior hs.good hp)

/-! ## Restrictions -/

theorem Regular.isoEmb_incl (hs : S.Regular 1) (hD : S.ThickSub D) :
    (S.sub D).IsoEmb S id := /-impl-/ by
  refine ⟨hs.good.embedding_incl hD, fun p hp => ?_, fun p hp v hv => ?_⟩
  · rw [Atlas.pull, Atlas.diff_incl hs.good hD hp, Mat.pull_one]
    rfl
  · rw [Atlas.diff_incl hs.good hD hp, Mat.one_mv]
    exact hv

theorem IsoAt.sub_dom (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n)
    (hD : S.ThickSub D) (hp : p ∈ (S.sub D).pts) :
    (S.sub D).IsoAt T f p := /-impl-/ by
  have hle : 𝓝[(S.sub D).pts] p ≤ 𝓝[S.pts] p := nhdsWithin_mono _ inter_subset_left
  refine isoAt_iff.mpr ⟨hf.map.sub_dom _, ?_⟩
  filter_upwards [((hf.map.of_le one_two).eventually hs.good.one ht.good.one hp.1).filter_mono hle,
    (isoAt_iff.mp hf).2.filter_mono hle, self_mem_nhdsWithin] with q hf h hq
  rw [hf.diff_sub_dom hs.good ht.good hD hq]
  exact ⟨h.eq, h.future⟩

theorem Iso.sub_dom (hf : S.Iso T f) (hs : S.Regular m) (ht : T.Regular n) (hD : S.ThickSub D) :
    (S.sub D).Iso T f := /-impl-/
  (iso_iff (hs.sub hD)).mpr fun _ hp => (hf.isoAt hp.1).sub_dom hs ht hD hp

theorem IsoEmb.sub_dom (hf : S.IsoEmb T f) (hs : S.Regular m) (ht : T.Regular n)
    (hD : S.ThickSub D) :
    (S.sub D).IsoEmb T f := /-impl-/
  (hf.iso.sub_dom hs ht hD).isoEmb (hf.emb.sub_dom hs.good ht.good hD one_two)

theorem IsoAt.of_sub_dom (hf : (S.sub D).IsoAt T f p)
    (hs : S.Regular m) (ht : T.Regular n) (hD : S.ThickSub D) (hp : p ∈ S.pts)
    (h : D ∈ 𝓝[S.pts] p) :
    S.IsoAt T f p := /-impl-/ by
  have hle : 𝓝[S.pts] p ≤ 𝓝[(S.sub D).pts] p :=
    nhdsWithin_le_of_mem (inter_mem self_mem_nhdsWithin h)
  have hm := hf.map.of_sub_dom hs.good hp h
  refine isoAt_iff.mpr ⟨hm, ?_⟩
  filter_upwards [(hm.of_le one_two).eventually hs.good.one ht.good.one hp,
    (isoAt_iff.mp hf).2.filter_mono hle, hle self_mem_nhdsWithin] with q hm h hq
  rw [← hm.diff_sub_dom hs.good ht.good hD hq]
  exact ⟨h.eq, h.future⟩

variable {E : Set T}

theorem IsoAt.sub_cod (hf : S.IsoAt T f p) (hs : S.Regular m) (ht : T.Regular n) (hp : p ∈ S.pts)
    (h : ∀ᶠ p in 𝓝[S.pts] p, f p ∈ E) :
    S.IsoAt (T.sub E) f p := /-impl-/ by
  refine isoAt_iff.mpr ⟨hf.map.sub_cod h, ?_⟩
  filter_upwards [(hf.map.of_le one_two).eventually hs.good.one ht.good.one hp,
    (isoAt_iff.mp hf).2, self_mem_nhdsWithin, h] with q hf h hq hq'
  rw [hf.diff_sub_cod hs.good ht.good hq hq']
  exact ⟨h.eq, h.future⟩

theorem Iso.sub_cod (hf : S.Iso T f) (hs : S.Regular m) (ht : T.Regular n)
    (h : MapsTo f S.pts E) :
    S.Iso (T.sub E) f := /-impl-/
  (iso_iff hs).mpr fun _ hp => (hf.isoAt hp).sub_cod hs ht hp h.evWithin

theorem IsoEmb.sub_cod (hf : S.IsoEmb T f) (hs : S.Regular m) (ht : T.Regular n)
    (h : MapsTo f S.pts E) :
    S.IsoEmb (T.sub E) f := /-impl-/
  (hf.iso.sub_cod hs ht h).isoEmb (hf.emb.sub_cod hs.good ht.good h one_two)

theorem IsoAt.of_sub_cod (hf : S.IsoAt (T.sub E) f p) (hs : S.Regular m) (ht : T.Regular n)
    (hp : p ∈ S.pts) :
    S.IsoAt T f p := /-impl-/ by
  have hm := hf.map.of_sub_cod hp
  refine isoAt_iff.mpr ⟨hm, ?_⟩
  filter_upwards [(hm.of_le one_two).eventually hs.good.one ht.good.one hp,
    (isoAt_iff.mp hf).2, self_mem_nhdsWithin, hf.map.mem] with q hm h hq hq'
  rw [← hm.diff_sub_cod hs.good ht.good hq hq'.2]
  exact ⟨h.eq, h.future⟩

theorem Iso.isoEmb_of_homeo (hf : S.Iso T f) (hs : S.Regular m)
    {t : Set T} {r : T → S} (he : HomeoOn S.pts t f r) : S.IsoEmb T f := /-impl-/
  hf.isoEmb (hf.map.embedding_of_homeo he fun _ hp =>
    Mat.mv_injective ((hf.isoAt hp).det hs hp))

/-- Local isometries are isometric embeddings on some neighborhood. -/
theorem IsoAt.exists_isoEmb (hf : S.IsoAt T f p) (hs : S.Regular 1) (ht : T.Regular 1)
    (hp : p ∈ S.pts) :
    ∃ D, RelOpen S.pts D ∧ p ∈ D ∧ (S.sub D).IsoEmb T f := /-impl-/ by
  obtain ⟨V, hV, hpV, -, r, he⟩ := (hf.map.of_le one_two).exists_homeo hs.good ht.good hp
    (Mat.mv_injective (hf.det hs hp))
  obtain ⟨D, hD, hpD, h⟩ := exists_relOpen hp
    (inter_mem (hV.nhds hpV) (hf.eventually hs ht hp))
  have hs' := hs.sub hD.thickSub
  have hi : (S.sub D).Iso T f := (iso_iff hs').mpr fun _ hp =>
    IsoAt.sub_dom (h hp.2).2 hs ht hD.thickSub hp
  exact ⟨D, hD, hpD, hi.isoEmb_of_homeo hs' (he.restrict (fun _ hp => (h hp.2).1))⟩

/-! ## Chart isometries -/

theorem Regular.isoEmb_pt (hs : S.Regular m) (hc : S.IsChart 2 c) :
    (S.inChart c).IsoEmb S c.pt := /-impl-/ by
  refine ⟨hc.embedding_pt hs.good, fun x hx => ?_, fun x hx v => ?_⟩
  · rw [Atlas.pull, hc.diff_pt hs.good hx]; rfl
  · rw [hc.diff_pt hs.good hx]
    exact future_pull.mp

theorem Regular.isoAt_coord (hs : S.Regular m) (hc : S.IsChart 2 c) (hp : p ∈ c.dom) :
    S.IsoAt (S.inChart c) c.coord p := /-impl-/ by
  refine isoAt_iff.mpr ⟨hc.mapAt_coord hs.good hp, ?_⟩
  filter_upwards [hc.dom_mem hp] with q hq
  rw [hc.diff_coord hs.good hq]
  exact ⟨hc.pull_metric hq _, fun _ => (ST.future_chart hc.toValid hq _).mpr⟩

theorem Regular.isoEmb_coord (hs : S.Regular m) (hc : S.IsChart 2 c) :
    (S.sub c.dom).IsoEmb (S.inChart c) c.coord := /-impl-/ by
  have hd := hc.isOpen.thickSub
  have hs' := hs.sub hd
  have hi : (S.sub c.dom).Iso (S.inChart c) c.coord :=
    (iso_iff hs').mpr fun _ hp => (hs.isoAt_coord hc hp.2).sub_dom hs (hs.chart_zero hc) hd hp
  exact hi.isoEmb_of_homeo hs' (hc.toHomeoOn.restrict inter_subset_right)

theorem Regular.isoEmb_congr (hs : S.Regular 1) {g' : S → Mat 4} {τ' : S → X 4}
    (hg : EqOn g' S.g S.pts) (ht : ∀ p ∈ S.pts, S.IsTime p (τ' p)) :
    ({ S with g := g', τ := τ' }).IsoEmb S id := /-impl-/ by
  refine ⟨hs.good.embedding_id, fun _ hp => (Atlas.pull_id hs.good hp _).trans (hg hp).symm,
    fun p hp v hv => ?_⟩
  rw [Atlas.diff_id hs.good hp, Mat.one_mv]
  apply ((hs.oriented _ hp).future_iff (ht p hp)).mpr
  rw [← hg hp]
  exact hv

/-- Chart isometric embedding with any representatives of metric and orientation. -/
theorem Regular.isoEmb_rep (hs : S.Regular 1) (hc : S.IsChart 2 c)
    (hg : EqOn G (c.metric S.g) c.box)
    (ht : ∀ x ∈ c.box, (S.inChart c).IsTime x (τ x)) :
    (coord c.box G τ).IsoEmb S c.pt := /-impl-/ by
  have hr := hs.chart hc
  exact (hs.isoEmb_pt hc).comp (hr.isoEmb_congr hg ht) (hr.congr hg ht) hr hs

section
variable {σ : X 4 → X 4} {t : Set (X 4)} {F : X 4 → X 4}

theorem iso_coord_iff :
    (coord s G τ).Iso (coord t H σ) F ↔
      MapsTo F s t ∧ CNear 2 F s ∧
      (∀ x ∈ s, (H (F x)).pull (eJac s F x) = G x) ∧
      ∀ x ∈ s, ∀ v, StableAttractors.Future (G x) (τ x) v →
        StableAttractors.Future (H (F x)) (σ (F x)) ((eJac s F x).mv v) := /-impl-/ by
  constructor
  · intro h
    obtain ⟨hm, hr⟩ := Atlas.map_euclid.mp h.map
    refine ⟨hm, hr, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← Atlas.diff_euclid hx (hm hx)]
      exact h.metric hx
    · rw [← Atlas.diff_euclid hx (hm hx)]
      exact h.future x hx
  · rintro ⟨hm, hr, hg, hv⟩
    refine ⟨Atlas.map_euclid.mpr ⟨hm, hr⟩, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Atlas.pull, Atlas.diff_euclid hx (hm hx)]
      exact hg x hx
    · rw [Atlas.diff_euclid hx (hm hx)]
      exact hv x hx

theorem iso_coord (hs : Thick s) (hm : MapsTo F s t)
    (hf : COn 2 F s) (hg : EqOn (pullMetric F H) G s)
    (hv : ∀ x ∈ s, ∀ v, StableAttractors.Future (G x) (τ x) v →
      StableAttractors.Future (H (F x)) (σ (F x)) ((jac F x).mv v)) :
    (coord s G τ).Iso (coord t H σ) F := /-impl-/ by
  have hj (x) (hx : x ∈ s) := eJac_of_cAt hs hx ((hf _ hx).of_le (WithTop.coe_le_coe.mpr one_two))
  refine iso_coord_iff.mpr ⟨hm, hf.cNear, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hj x hx]; exact hg hx
  · rw [hj x hx]; exact hv _ hx

end

/-! ## Spacetimes locally isometric to regular ones -/

-- begin internal

/-- Local pushforward of a chart-constant vector field is continuous
(in target chart components). -/
private theorem pushed_cont (hs : S.Good m) (ht : T.Regular n)
    (hf : S.MapAt T.toAtlas 1 f p) (hc : S.IsChart 1 c) (hb : T.IsChart 1 b)
    (hp : p ∈ c.dom) (hq : f p ∈ b.dom) (u : X 4) :
    ContinuousWithinAt (fun q => (b.jac (f q)).mv ((S.diff T.toAtlas f q).mv
      ((c.jac q).inv.mv u))) S.pts p := by
  have hn := (hf.in_chart hs ht.good hc hb hp hq).eJac_reg (k := 0) hc.thick
  have cont := (hn.mv (cNearAt_const (c := u))).continuousWithinAt (hc.maps hp)
  unfold ContinuousWithinAt
  have t := cont.tendsto.comp (hc.coord_tendsto hp)
  rw [hf.eJac_chart hs ht.good hc hb hp hq, Mat.mm_mv, Mat.mm_mv] at t
  refine t.congr' ?_
  filter_upwards [hf.eventually hs.one ht.good.one (hc.mem hp),
    hc.dom_mem hp, hf.tendsto (hb.dom_mem hq)] with y hf hy hy'
  rw [Function.comp_apply, hf.eJac_chart hs ht.good hc hb hy hy', Mat.mm_mv, Mat.mm_mv]

-- end internal

/-- Regularity induced by local isometries: given pointwise orientation
and around each point some isometry into a regular spacetime (of relevant
order), deduce both metric regularity and continuity of the future cone. -/
theorem regular_of_isoAt (hs : S.Good (k+1))
    (ho : ∀ p ∈ S.pts, Oriented (S.g p) (S.τ p))
    (h : ∀ p ∈ S.pts, ∃ (T : ST) (f : S → T),
      T.Regular k ∧ S.MapAt T.toAtlas (k+1) f p ∧ S.IsoAt T f p) :
    S.Regular k := /-impl-/ by
  refine regular_of_local hs ho fun p hp => ?_
  obtain ⟨T, f, ht, hf, hi⟩ := h p hp
  obtain ⟨c, hc, hpc⟩ := hs.exists_chart hp
  have hq := hf.mem_pts hp
  obtain ⟨b, hb, hqb⟩ := ht.good.exists_chart hq
  have hf' := hf.of_le (one_le_step k)
  refine ⟨c, hc, hpc, ?_, ?_⟩
  · refine (hf'.pull_near hs ht.good hc hb hpc hqb (hf.in_chart hs ht.good hc hb hpc hqb)
      (ht.metric.in_chart ht.good hb _ (hb.maps hqb))).congr ?_
    filter_upwards [(hc.pt_tendsto' hpc).eventually hi.metric] with y he
    rw [Chart.metric, Chart.metric, he]
  -- Transfer continuity of orientation. Test a timelike vector u,
  -- extended in the source chart with components v. In the target chart
  -- it varies continuously; hence its pushforward remains future timelike.
  obtain ⟨u, hu⟩ : ∃ u, S.Timelike p u := ⟨_, (ho p hp).timelike_dual⟩
  let v := (c.jac p).mv u
  let w q := (c.jac q).inv.mv v
  have hw : S.Timelike p (w p) := by simpa [w, v, Mat.inv_mv_mv (hc.det _ hpc)] using hu
  have he := ht.timelike_chart hb hqb
    (((hi.rigid hp).timelike_iff (ho p hp) (ht.oriented _ hq) _).mp hw)
    hf.tendsto (w := fun q => (S.diff T.toAtlas f q).mv (w q))
    (pushed_cont hs ht hf' hc.one hb.one hpc hqb v)
  have he' : ∀ᶠ q in 𝓝[S.pts] p, S.Timelike q (w q) := by
    filter_upwards [he, (isoAt_iff.mp hi).2, self_mem_nhdsWithin, hf.mem]
      with q he h hq hq'
    exact (h.timelike_iff (ho _ hq) (ht.oriented _ hq') _).mpr he
  exact ⟨v, ((hc.pt_tendsto' hpc).eventually he').mono fun _ hy => timelike_pull.mpr hy⟩

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
