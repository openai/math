module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyRound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasLocal
public import Mathlib.Analysis.Convex.Basic
-- begin internal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasChart
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Short paths API

The local short-path and closedness condition `RoundAt` holds e.g.
on closed convex sets. Transfer under local C¹ diffeomorphisms
and between manifold charts.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive

set_option autoImplicit false

variable {d e : ℕ} {s : Set (X d)} {x : X d}

/-- Transfer across a local C¹ isomorphism:
push the compact neighborhood and paths forward. -/
theorem RoundAt.image {t : Set (X e)} {y : X e} {f : X d → X e} {g : X e → X d}
    (h : RoundAt s x) (hx : x ∈ s) (hy : y ∈ t)
    (hf : CNearAt 1 f s x) (hg : CNearAt 1 g t y)
    (hm : map f (𝓝[s] x) = 𝓝[t] y) (he : ∀ᶠ p in 𝓝[s] x, g (f p) = p) :
    RoundAt t y := /-impl-/ by
  -- Use C¹ representatives and local bounds.
  obtain ⟨F, eF, hF⟩ := hf.extension hx
  obtain ⟨G, eG, hG⟩ := hg.extension hy
  rw [← map_congr eF] at hm
  obtain ⟨B, w, hw, hB⟩ := hG.exists_lipschitzOnWith
  obtain ⟨A, hA⟩ := exists_gt ‖fderiv ℝ F x‖
  have hA₀ := (norm_nonneg _).trans hA.le
  have hd : ∀ᶠ p in 𝓝 x, DifferentiableAt ℝ F p ∧ ‖fderiv ℝ F p‖ ≤ A :=
    ((hF.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)).and
      ((hF.continuousAt_fderiv one_ne_zero).norm (ge_mem_nhds hA))
  constructor
  intro v hv
  have ht : Tendsto F (𝓝[s] x) (𝓝[t] y) := hm.le
  have hu : ∀ᶠ p in 𝓝[s] x, F p ∈ t ∩ v ∧ F p ∈ w ∧ G (F p) = p := by
    filter_upwards [ht (inter_mem self_mem_nhdsWithin hv), ht (nhdsWithin_le_nhds hw),
      ht.eventually eG, eF, he] with p hm hw eqg eqf eq
    exact ⟨hm, hw, by rw [eqg, eqf, eq]⟩
  obtain ⟨K, hK, cK, sK, L, hL, short⟩ := h.basis _ (hu.and (nhdsWithin_le_nhds hd))
  refine ⟨F '' K, ?_, cK.image_of_continuousOn ?_, image_subset_iff.mpr (fun _ hp => (sK hp).2.1.1),
    A * (L * B), mul_nonneg hA₀ (mul_nonneg hL B.coe_nonneg), ?_⟩
  · rw [← hm]
    exact image_mem_map hK
  · exact fun _ hp => (sK hp).2.2.1.continuousAt.continuousWithinAt
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨a⟩ := short p hp q hq
    apply a.map hL (fun _ hz => hz.2.1.1) (fun _ hz => hz.2.2)
    obtain ⟨pw, ep⟩ := (sK hp).2.1.2
    obtain ⟨qw, eq⟩ := (sK hq).2.1.2
    simpa only [ep, eq] using hB.dist_le_mul _ pw _ qw

theorem RoundAt.congr {s' : Set (X d)} (h : RoundAt s x) (hx : x ∈ s')
    (he : s =ᶠ[𝓝 x] s') : RoundAt s' x := /-impl-/ by
  have hs : x ∈ s := (iff_of_eq he.self_of_nhds).mpr hx
  exact h.image hs hx cNearAt_id cNearAt_id
    (map_id.trans (nhdsWithin_eq_iff_eventuallyEqSet.mpr he)) (.of_forall fun _ => rfl)

theorem roundAt_of_convex (hs : IsClosed s) (hc : Convex ℝ s) : RoundAt s x := /-impl-/ by
  constructor
  intro v hv
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_nhdsWithin_iff_eventually.mp hv)
  have sub : Metric.closedBall x r ∩ s ⊆ s ∩ v := fun _ hp => ⟨hp.2, h hp.1 hp.2⟩
  refine ⟨_, inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x hr)) self_mem_nhdsWithin,
    (isCompact_closedBall ..).inter_right hs, sub, 1, zero_le_one, fun a ha b hb => ?_⟩
  exact Whitney.seg_arc ((((convex_closedBall ..).inter hc).segment_subset ha hb).trans sub)

theorem roundAt_of_mem (hx : s ∈ 𝓝 x) : RoundAt s x := /-impl-/
  (roundAt_of_convex isClosed_univ convex_univ).congr (mem_of_mem_nhds hx)
    ((eventually_mem_set.mpr hx).mono fun _ ha =>
      propext ⟨fun _ => ha, fun _ => True.intro⟩)

namespace Atlas

variable {M : Atlas d} {p : M} {k : ℕ∞} {c : Chart d M}

theorem Interior.roundAt (hp : M.Interior p) : M.RoundAt p := /-impl-/
  fun _ hc hpc => roundAt_of_mem (mem_interior_iff_mem_nhds.mp (hp.2 hc hpc))

/-- To check roundness at a point it suffices to check in one chart (or
even a chart compatible to order 1). -/
theorem roundAt_of_isChart {l : ℕ∞} (hM : M.Good k)
    (hc : M.IsChart l c) (hp : p ∈ c.dom) (hr : StableAttractors.RoundAt c.box (c.coord p)) :
    M.RoundAt p := /-impl-/ by
  intro b hb hp'
  have vb := hM.valid hb
  apply hr.image (hc.maps hp) (vb.maps hp') ((hc.to_compat hb).one.near hp hp')
    ((hc.from_compat hb).one.near hp' hp)
  · rw [← map_map, hc.pt_map' hp, vb.coord_map hp']
  · filter_upwards [self_mem_nhdsWithin, (hc.pt_tendsto' hp).eventually (vb.dom_mem hp')]
      with y hy hy'
    exact (congrArg c.coord (vb.left hy')).trans (hc.right hy)

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
