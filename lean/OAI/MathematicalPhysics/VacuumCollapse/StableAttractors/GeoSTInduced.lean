module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTSecond
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTPullData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzNormal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

-- internal

/-!
# Data induced on spacelike slices

Second form with future unit normal, with the convention
`k = Lie_n(g) / 2` on tangential vectors.
Formulas for arbitrary charts and local representatives.

Only `Spacelike` and related notions up to and including the first
section are general to any dimension; for normals and data we specialize
to 3-dimensional slices in our spacetimes. No embedding assumption.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

namespace ST
open Atlas.Extensions
variable {S T : ST} {k m n l i j : ℕ∞}

variable {G : X 4 → Mat 4} {τ : X 4 → X 4}

/-! ## Spacelike maps -/

section
variable {d e : ℕ}
variable {M : Atlas d} {p : M}
  {f f' : M → S} {g : S → T}
  {c : Chart d M} {b : Chart 4 S}
  {F : X d → X 4}

theorem Spacelike.spacelikeAt (h : S.Spacelike M f) (hp : p ∈ M.pts) :
    S.SpacelikeAt M f p := /-impl-/
  h _ hp

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef.injective_pull {g : Mat d} {A : Mat d e}
    (h : (g.pull A).PosDef) : Function.Injective A.mv := /-impl-/ by
  intro u v he
  by_contra hn
  have := h.pos (u-v) (sub_ne_zero.mpr hn)
  simp [Mat.mv_sub, he] at this

theorem SpacelikeAt.immersion (h : S.SpacelikeAt M f p) :
    Function.Injective (M.diff S.toAtlas f p).mv := /-impl-/
  Mat.PosDef.injective_pull h

theorem SpacelikeAt.congr (h : S.SpacelikeAt M f p) (hM : M.Good m) (hp : p ∈ M.pts)
    (he : f' =ᶠ[𝓝[M.pts] p] f) :
    S.SpacelikeAt M f' p := /-impl-/ by
  rwa [SpacelikeAt, Atlas.pull_congr hM hp he]

theorem Spacelike.congr (h : S.Spacelike M f) (hM : M.Good m) (he : EqOn f' f M.pts) :
    S.Spacelike M f' := /-impl-/
  fun _ hp => (h.spacelikeAt hp).congr hM hp he.evWithin

theorem spacelikeAt_chart (hf : M.MapAt S.toAtlas 1 f p) (hM : M.Good m) (hs : S.Regular n)
    (hc : M.IsChart i c) (hb : S.IsChart j b)
    (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hG : b.RepMetricAt k S.g (b.coord (f p)) G) :
    S.SpacelikeAt M f p ↔ (pullMetric F G (c.coord p)).PosDef := /-impl-/ by
  rw [hf.pull_rep hM hs.good hc hb hp hq hF hG, hc.metric_posDef (hc.maps hp), hc.left hp]

/-- Spacelikeness is open for C¹ maps. -/
theorem SpacelikeAt.eventually (h : S.SpacelikeAt M f p) (hf : M.MapAt S.toAtlas 1 f p)
    (hM : M.Good m) (hs : S.Regular n) (hp : p ∈ M.pts) :
    ∀ᶠ q in 𝓝[M.pts] p, S.SpacelikeAt M f q := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hM.one.exists_chart hp
  obtain ⟨b, hb, hq⟩ := hs.good.one.exists_chart (hf.mem_pts (hc.mem hp))
  have ht := hf.pull_near (k := 0) hM hs.good hc hb hp hq (hf.in_chart hM hs.good hc hb hp hq)
    ((hs.of_le bot_le).metric.in_chart hs.good hb _ (hb.maps hq))
  have hx := hc.maps hp
  have hh := (hc.metric_posDef (g := M.pull S.toAtlas f S.g) hx).mpr (by rwa [hc.left hp])
  filter_upwards [hc.dom_mem hp, hf.mem,
    ((ht.continuousWithinAt hx).tendsto.comp (hc.coord_tendsto hp)).eventually hh.eventually]
    with q hq hm hh
  have h' := (hc.metric_posDef (hc.maps hq)).mp (hh (by
    rw [Function.comp_apply, hc.metric_coord hq]
    exact ((hs.isMetric hm).symm.pull _).pull _))
  rwa [hc.left hq] at h'

theorem IsoAt.pull_comp (hg : S.IsoAt T g (f p)) (hf : M.MapAt S.toAtlas 1 f p)
    (hM : M.Good m) (hs : S.Regular n) (ht : T.Regular l) (hp : p ∈ M.pts) :
    M.pull T.toAtlas (g ∘ f) T.g p = M.pull S.toAtlas f S.g p := /-impl-/ by
  rw [(hg.map.of_le (one_le_step 1)).pull_comp hf hM hs.good ht.good hp]
  exact congrArg (fun A => Mat.pull A (M.diff S.toAtlas f p)) (hg.eq (hf.mem_pts hp))

theorem IsoAt.spacelikeAt_iff (hg : S.IsoAt T g (f p)) (hf : M.MapAt S.toAtlas 1 f p)
    (hM : M.Good m) (hs : S.Regular n) (ht : T.Regular l) (hp : p ∈ M.pts) :
    T.SpacelikeAt M (g ∘ f) p ↔ S.SpacelikeAt M f p := /-impl-/ by
  rw [SpacelikeAt, hg.pull_comp hf hM hs ht hp]

theorem Iso.spacelike_iff (hg : S.Iso T g) (hf : M.Map S.toAtlas 1 f)
    (hM : M.Good m) (hs : S.Regular n) (ht : T.Regular l) :
    T.Spacelike M (g ∘ f) ↔ S.Spacelike M f := /-impl-/
  forall₂_congr fun _ hp => (hg.isoAt (hf.maps hp)).spacelikeAt_iff (hf.mapAt hp) hM hs ht hp

theorem SpacelikeAt.precomp {N : Atlas e} {u : N → M} {q : N}
    (h : S.SpacelikeAt M f (u q)) (hf : M.MapAt S.toAtlas 1 f (u q))
    (hu : N.MapAt M 1 u q)
    (hN : N.Good i) (hM : M.Good m) (hs : S.Regular n)
    (hq : q ∈ N.pts) (hd : Function.Injective (N.diff M u q).mv) :
    S.SpacelikeAt N (f ∘ u) q := /-impl-/ by
  rw [SpacelikeAt, hf.pull_comp hu hN hM hs.good hq]
  exact Mat.PosDef.pull_of_injective h hd

theorem spacelikeAt_precomp_iff {N : Atlas d} {u : N → M} {q : N}
    (hf : M.MapAt S.toAtlas 1 f (u q)) (hu : N.MapAt M 1 u q)
    (hN : N.Good i) (hM : M.Good m) (hs : S.Regular n) (hq : q ∈ N.pts) :
    S.SpacelikeAt N (f ∘ u) q ↔
      S.SpacelikeAt M f (u q) ∧ (N.diff M u q).det ≠ 0 := /-impl-/ by
  refine ⟨fun h => ?_, fun h => h.1.precomp hf hu hN hM hs hq (Mat.mv_injective h.2)⟩
  rw [SpacelikeAt, hf.pull_comp hu hN hM hs.good hq, Atlas.pull] at h
  have hd := Mat.det_ne_iff.mpr h.injective_pull
  have hd' : (N.diff M u q).inv.det ≠ 0 := by simp [hd]
  refine ⟨?_, hd⟩
  have h' := h.pull hd'
  rwa [Mat.pull_inv_cancel _ hd] at h'

theorem Spacelike.precomp {N : Atlas e} {u : N → M}
    (h : S.Spacelike M f) (hf : M.Map S.toAtlas 1 f)
    (hu : N.Embedding M 1 u)
    (hN : N.Good i) (hM : M.Good m) (hs : S.Regular n) :
    S.Spacelike N (f ∘ u) := /-impl-/
  fun _ hp => (h.spacelikeAt (hu.maps hp)).precomp (hf.mapAt (hu.maps hp))
    (hu.mapAt hp) hN hM hs hp (hu.immersion _ hp)

theorem spacelikeAt_coord {s : Set (X d)} {t : Set (X 4)} {x : X d}
    (hs : Thick s) (hx : x ∈ s) (hx' : F x ∈ t) (hF : CAt 1 F x) :
    (coord t G τ).SpacelikeAt (Atlas.euclid s) F x ↔ (pullMetric F G x).PosDef := /-impl-/ by
  rw [SpacelikeAt, Atlas.pull, Atlas.diff_euclid hx hx', eJac_of_cAt hs hx hF]
  rfl

end

/-! ## Normal -/

variable {M : Atlas 3} {p : M}
  {f f' : M → S} {g : S → T}
  {c : Chart 3 M} {b : Chart 4 S}
  {F : X 3 → X 4}
variable {v : X 4}

section
variable (h : S.SpacelikeAt M f p) (hs : S.Regular n) (hq : f p ∈ S.pts)
include h hs hq

/-- Normal is future, unit timelike and orthogonal to the image of the differential. -/
theorem SpacelikeAt.isNormal :
    S.IsNormal M f p (S.normal M f p) := /-impl-/ by
  have ho := hs.oriented _ hq
  exact Classical.epsilon_spec (p := S.IsNormal M f p)
    ⟨_, (ho.unitNormal_timelike h).future, ho.unitNormal_unit h, ho.unitNormal_ortho h⟩

theorem SpacelikeAt.normal_eq_unitNormal :
    S.normal M f p = (S.g (f p)).unitNormal (S.τ (f p)) (M.diff S.toAtlas f p) := /-impl-/ by
  obtain ⟨a, b, c⟩ := h.isNormal hs hq
  exact ((hs.oriented _ hq).unitNormal_unique h a b c).symm

theorem SpacelikeAt.normal_timelike : S.Timelike (f p) (S.normal M f p) := /-impl-/ by
  rw [h.normal_eq_unitNormal hs hq]
  exact (hs.oriented _ hq).unitNormal_timelike h

theorem SpacelikeAt.normal_unit :
    (S.g (f p)).bil (S.normal M f p) (S.normal M f p) = -1 := /-impl-/
  (h.isNormal hs hq).2.1

theorem SpacelikeAt.normal_ortho (w) :
    (S.g (f p)).bil (S.normal M f p) ((M.diff S.toAtlas f p).mv w) = 0 := /-impl-/
  (h.isNormal hs hq).2.2 w

theorem SpacelikeAt.normal_eq (hv : S.IsNormal M f p v) : S.normal M f p = v := /-impl-/
  (h.normal_eq_unitNormal hs hq).trans ((hs.oriented _ hq).unitNormal_unique h hv.1 hv.2.1 hv.2.2)

theorem SpacelikeAt.normal_rev :
    S.rev.normal M f p = -(S.normal M f p) := /-impl-/ by
  obtain ⟨a, b, c⟩ := h.isNormal hs hq
  refine SpacelikeAt.normal_eq (S := S.rev) h hs.rev hq ⟨a.neg, ?_, ?_⟩
  · simpa [rev] using b
  · simpa [rev] using c

end

theorem normal_congr (hM : M.Good m) (hp : p ∈ M.pts) (he : f =ᶠ[𝓝[M.pts] p] f') :
    S.normal M f p = S.normal M f' p := /-impl-/ by
  unfold normal
  congr 1
  funext v
  rw [IsNormal, he.self_of_nhdsWithin hp, Atlas.diff_congr hM hp he]
  rfl

theorem IsoAt.normal_map (hg : S.IsoAt T g (f p)) (h : S.SpacelikeAt M f p)
    (hf : M.MapAt S.toAtlas 1 f p)
    (hM : M.Good m) (hs : S.Regular n) (ht : T.Regular l) (hp : p ∈ M.pts) :
    (S.diff T.toAtlas g (f p)).mv (S.normal M f p) = T.normal M (g ∘ f) p := /-impl-/ by
  have hq := hf.mem_pts hp
  obtain ⟨a, b, c⟩ := h.isNormal hs hq
  refine (((hg.spacelikeAt_iff hf hM hs ht hp).mpr h).normal_eq ht (hg.map.mem_pts hq)
    ⟨(hg.future_iff hs ht hq).mpr a, (hg.bil hq _ _).trans b, fun w => ?_⟩).symm
  rw [(hg.map.of_le (one_le_step 1)).diff_comp hf hM hs.good ht.good hp, Mat.mm_mv]
  exact (hg.bil hq _ _).trans (c w)

/-- Normal computed in charts using any metric representative. -/
theorem SpacelikeAt.normal_chart (h : S.SpacelikeAt M f p)
    (hf : M.MapAt S.toAtlas 1 f p) (hM : M.Good m) (hs : S.Regular n)
    (hc : M.IsChart i c) (hb : S.IsChart j b)
    (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hG : b.RepMetricAt k S.g (b.coord (f p)) G) :
    (b.jac (f p)).mv (S.normal M f p) =
      (G (b.coord (f p))).unitNormal (b.cov S.τ (b.coord (f p))) (jac F (c.coord p)) := /-impl-/ by
  obtain ⟨a, d, e⟩ := h.isNormal hs (hb.mem hq)
  have ho := hs.oriented_chart hb.toValid (hb.maps hq)
  have hs' := (spacelikeAt_chart hf hM hs hc hb hp hq hF hG).mp h
  have hn := (hf.normal_chart_iff hM hs.good hc hb hp hq hF hG).mpr e
  unfold pullMetric at hs'
  rw [hF.coord_map hc.toValid hp, hG.eq_at (hb.maps hq)] at hs' hn
  rw [hG.eq_at (hb.maps hq)]
  exact (ho.unitNormal_unique hs' ((future_chart hb.toValid hq _).mpr a)
    ((hb.bil_metric hq _ _ _).trans d) hn).symm

/-! ## Induced data formulas -/

theorem induced_congr (hM : M.Good m) (hp : p ∈ M.pts) (he : f =ᶠ[𝓝[M.pts] p] f') :
    (S.induced M f).eval p = (S.induced M f').eval p := /-impl-/ by
  simp only [CData.eval, induced]
  rw [Atlas.pull_congr hM hp he, normal_congr hM hp he, Atlas.second_congr hM hp he]

theorem induced_eqOn (hM : M.Good m) (he : EqOn f f' M.pts) :
    EqOn (S.induced M f).eval (S.induced M f').eval M.pts := /-impl-/
  fun _ hp => induced_congr hM hp he.evWithin

theorem induced_symm (hf : M.MapAt S.toAtlas 2 f p) (hM : M.Good 2) (hs : S.Regular 1)
    (hp : p ∈ M.pts) :
    ((S.induced M f).2 p).Symm := /-impl-/
  hf.second_symm hM hs.goodMetric hp _

section
variable (h : S.SpacelikeAt M f p)
  (hf : M.MapAt S.toAtlas 2 f p) (hM : M.Good 2) (hs : S.Regular 1)
  (hc : M.IsChart 2 c) (hb : S.IsChart 2 b)
  (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
  (hF : RepAt 2 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
  (hG : b.RepMetricAt 1 S.g (b.coord (f p)) G)
include h hf hM hs hc hb hp hq hF hG

/-- Induced data computed in charts. -/
theorem SpacelikeAt.induced_chart :
    (c.data (S.induced M f)).eval (c.coord p) =
      (StableAttractors.induced F G (b.cov S.τ)).eval (c.coord p) := /-impl-/ by
  have hf₁ := hf.of_le (one_le_step 1)
  have hF₁ := hF.of_le (one_le_step 1)
  simp only [CData.eval, induced, StableAttractors.induced]
  rw [← hf₁.pull_rep hM hs.good hc hb hp hq hF₁ hG,
    hc.metric_coord hp,
    hf.second_chart hM hs.goodMetric hc hb hp hq hF hG (h.normal_ortho hs (hb.mem hq)),
    Mat.pull_inv_cancel _ (hc.det _ hp), h.normal_chart hf₁ hM hs hc hb hp hq hF₁ hG,
    hF.coord_map hc.toValid hp]

/-- As `induced_chart` but allowing a different orientation covector field
(e.g. constant), as long as it represents the future cone at the point. -/
theorem SpacelikeAt.induced_chart_time
    (ht : (S.inChart b).IsTime (b.coord (f p)) (τ (b.coord (f p)))) :
    (c.data (S.induced M f)).eval (c.coord p) =
      (StableAttractors.induced F G τ).eval (c.coord p) := /-impl-/ by
  have hn := (spacelikeAt_chart (hf.of_le (one_le_step 1)) hM hs hc hb hp hq
    (hF.of_le (one_le_step 1)) hG).mp h
  rw [pullMetric, hF.coord_map hc.toValid hp, hG.eq_at (hb.maps hq)] at hn
  rw [h.induced_chart hf hM hs hc hb hp hq hF hG]
  simp only [CData.eval, StableAttractors.induced]
  rw [hF.coord_map hc.toValid hp, hG.eq_at (hb.maps hq),
    (hs.oriented_chart hb.toValid (hb.maps hq)).unitNormal_time hn ht]

end

/-- Isometry invariance of induced data. -/
theorem IsoAt.induced_map (hg : S.IsoAt T g (f p)) (h : S.SpacelikeAt M f p)
    (hf : M.MapAt S.toAtlas 2 f p) (hM : M.Good 2) (hs : S.Regular 1) (ht : T.Regular 1)
    (hp : p ∈ M.pts) :
    (T.induced M (g ∘ f)).eval p = (S.induced M f).eval p := /-impl-/ by
  have hf₁ := hf.of_le (one_le_step 1)
  simp only [CData.eval, induced]
  rw [hg.pull_comp hf₁ hM hs ht hp, ← hg.normal_map h hf₁ hM hs ht hp,
    hg.metricIsoAt.second_postcomp hf hM hs.goodMetric ht.goodMetric hp]

theorem Iso.induced_map (hg : S.Iso T g) (h : S.Spacelike M f)
    (hf : M.Map S.toAtlas 2 f) (hM : M.Good 2) (hs : S.Regular 1) (ht : T.Regular 1) :
    EqOn (T.induced M (g ∘ f)).eval (S.induced M f).eval M.pts := /-impl-/
  fun _ hp => (hg.isoAt (hf.maps hp)).induced_map (h _ hp) (hf.mapAt hp) hM hs ht hp

theorem SpacelikeAt.induced_rev (h : S.SpacelikeAt M f p) (hs : S.Regular n) (hq : f p ∈ S.pts) :
    (S.rev.induced M f).2 p = -((S.induced M f).2 p) := /-impl-/ by
  simp only [induced]
  rw [h.normal_rev hs hq, Atlas.second_neg]

variable {N : Atlas 3} {u : N → M} {q : N}

theorem SpacelikeAt.normal_precomp (h : S.SpacelikeAt M f (u q))
    (hf : M.MapAt S.toAtlas 1 f (u q)) (hu : N.MapAt M 1 u q)
    (hN : N.Good i) (hM : M.Good m) (hs : S.Regular n)
    (hq : q ∈ N.pts) (hd : (N.diff M u q).det ≠ 0) :
    S.normal N (f ∘ u) q = S.normal M f (u q) := /-impl-/ by
  have hp := hf.mem_pts (hu.mem_pts hq)
  obtain ⟨a, b, c⟩ := h.isNormal hs hp
  refine (h.precomp hf hu hN hM hs hq (Mat.mv_injective hd)).normal_eq hs hp
    ⟨a, b, fun w => ?_⟩
  rw [hf.diff_comp hu hN hM hs.good hq, Mat.mm_mv]
  exact c _

/-- Induced data transform as tensors on precomposition. -/
theorem SpacelikeAt.induced_precomp (h : S.SpacelikeAt M f (u q))
    (hf : M.MapAt S.toAtlas 2 f (u q)) (hu : N.MapAt M 2 u q)
    (hN : N.Good 2) (hM : M.Good 2) (hs : S.Regular 1)
    (hq : q ∈ N.pts) (hd : (N.diff M u q).det ≠ 0) :
    (S.induced N (f ∘ u)).eval q =
      (N.pullData M u (S.induced M f)).eval q := /-impl-/ by
  have hf₁ := hf.of_le (one_le_step 1)
  have hu₁ := hu.of_le (one_le_step 1)
  simp only [CData.eval, induced, Atlas.pullData]
  rw [hf₁.pull_comp hu₁ hN hM hs.good hq, h.normal_precomp hf₁ hu₁ hN hM hs hq hd,
    hf.second_precomp hu hN hM hs.goodMetric hq (h.normal_ortho hs (hf.mem_pts (hu.mem_pts hq)))]
  rfl

theorem Spacelike.induced_precomp (h : S.Spacelike M f)
    (hf : M.Map S.toAtlas 2 f) (hu : N.Embedding M 2 u)
    (hN : N.Good 2) (hM : M.Good 2) (hs : S.Regular 1) :
    EqOn (S.induced N (f ∘ u)).eval
      (N.pullData M u (S.induced M f)).eval N.pts := /-impl-/
  fun _ hq => (h.spacelikeAt (hu.maps hq)).induced_precomp
    (hf.mapAt (hu.maps hq)) (hu.mapAt hq) hN hM hs hq
    (Mat.det_ne_iff.mpr (hu.immersion _ hq))

theorem induced_coord {s : Set (X 3)} {t : Set (X 4)} {x : X 3}
    (hs : Thick s) (hx : x ∈ s) (hm : ∀ᶠ y in 𝓝[s] x, F y ∈ t)
    (hF : CAt 2 F x) (ht : (coord t G τ).Regular 1)
    (hG : MetricAt 1 G (F x)) (h : (pullMetric F G x).PosDef) :
    ((coord t G τ).induced (Atlas.euclid s) F).eval x =
      (StableAttractors.induced F G τ).eval x := /-impl-/ by
  have hq := hm.self_of_nhdsWithin hx
  have hM := Atlas.good_euclid (k := 2) hs
  have hf := (Atlas.mapAt_from_euclid hx).mpr
    ((Atlas.plotAt_euclid hx).mpr ⟨hm, CNearAt.of_cAt hF (by simp)⟩)
  have hd : CAt 1 F x := hF.of_le (WithTop.coe_le_coe.mpr (one_le_step 1))
  have hs' := (spacelikeAt_coord (τ := τ) hs hx hq hd).mpr h
  simpa only [Chart.data_euclid, Chart.euclid_cov, Chart.euclid_coord, id_eq] using
    hs'.induced_chart (F := F) hf hM ht (hM.isChart Atlas.euclid_mem)
      (ht.good.isChart Atlas.euclid_mem) hx hq ⟨EventuallyEq.refl _ _, hF⟩
      (Chart.repMetricAt_euclid hG)

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
