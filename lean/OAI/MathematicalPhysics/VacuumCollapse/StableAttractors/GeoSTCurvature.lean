module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTConnection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality

-- internal

/-!
# Curvature

Tensoriality including thick boundaries. For a C² isometry pullback,
upgrade the map on the interior before using C³ coordinate naturality.
Pass the identity to boundary points by continuity. Hence we can work
uniformly with C² isometries and C² charts (with C² metric representatives).

Chart formulas here assume global metric regularity (order two):
recall that the definitions use *global* extensions off the chart boxes.
But we prove the formulas with arbitrary *local* representatives.

Key step: `MetricIsoAt.curvature_to_chart` computes curvature on the
source (defined using one chart) using any chart on the target. Apply
to the identity to get true chart independence; apply to the chosen
chart on the target to get isometry invariance.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

namespace Thick

variable {d : ℕ} {s : Set (X d)} {x : X d}
  {G H : X d → Mat d} {F : X d → X d}

/-- Coordinate curvature naturality at a thick boundary. -/
theorem curvature_pull (hs : Thick s) (hx : x ∈ s)
    (hF : CAt 2 F x) (hG : MetricAt 2 G x)
    (hH : MetricAt 2 H (F x)) (he : pullMetric F H =ᶠ[𝓝[s] x] G) :
    riem G x = (riem H (F x)).pull (jac F x) ∧
    ric G x = (ric H (F x)).pull (jac F x) := /-impl-/ by
  -- Pass from interior identity by continuity on both sides.
  have he' : ∀ᶠ y in 𝓝[s] x,
      pullMetric F H y = G y ∧ CAt 2 F y ∧ MetricAt 2 G y ∧ MetricAt 2 H (F y) :=
    he.and (((hF.ev (by simp)).and ((hG.ev (by simp)).and
      (hF.continuousAt.eventually (hH.ev (by simp))))).filter_mono nhdsWithin_le_nhds)
  rw [← Prod.mk.injEq]
  have hj : CAt 0 (jac F) x := jac_reg (hF.lower (one_le_step 1))
  have hv : CAt 0 F x := hF.lower bot_le
  refine congr_boundary (hs hx) he' (fun y hy => ?_)
    ((riem_reg (k := 0) hG.reg hG.det).continuousAt.prodMk
      (ric_reg (k := 0) hG.reg hG.det).continuousAt)
    ((((riem_reg (k := 0) hH.reg hH.det).chain hv).pull4 hj).continuousAt.prodMk
      (((ric_reg (k := 0) hH.reg hH.det).chain hv).pull hj).continuousAt)
  -- Interior: arbitrary point where hypotheses hold on an ambient neighborhood.
  obtain ⟨he, hF, hG, hH⟩ := hy.self_of_nhds
  have e : pullMetric F H =ᶠ[𝓝 y] G := hy.mono fun _ h => h.1
  have h₃ := reg_of_pullMetric hF hG hH e
  have hd := det_of_pullMetric hG.det he
  exact Prod.ext ((riem_congr e.symm).trans (riem_pull hH h₃ hd))
    ((ric_congr e.symm).trans (ric_pull hH h₃ hd))

end Thick

/-! ## Curvature naturality for metric atlases -/

namespace Atlas

variable {d : ℕ} {k n : ℕ∞}
  {M : Atlas d} {N : Atlas d}
  {p : M} {c : Chart d M} {b : Chart d N}
  {g : M → Mat d} {h : N → Mat d}
  {G : X d → Mat d} {H : X d → Mat d}
  {f : M → N} {x : X d}

/-- Curvature computed in the target chart. -/
theorem MetricIsoAt.curvature_to_chart (hf : M.MetricIsoAt N g h f p)
    (hg : M.GoodMetric 2 g) (hN : N.Good n) (hb : N.IsChart 2 b)
    (hp : p ∈ M.pts) (hq : f p ∈ b.dom)
    (hH : b.RepMetricAt 2 h (b.coord (f p)) H) :
    M.riemann g p = ((riem H (b.coord (f p))).pull (b.jac (f p))).pull (M.diff N f p) ∧
    M.ricci g p = ((ric H (b.coord (f p))).pull (b.jac (f p))).pull (M.diff N f p) := /-impl-/ by
  obtain ⟨hc, hpc, hG⟩ := hg.preferred_chart hp
  obtain ⟨F, hF⟩ := hf.map.exists_rep hg.good hN (hc.of_le le_self_add) hb hpc hq
  have hF₁ := hF.of_le (one_le_step 1)
  have he := hf.pull_rep hg.good hN hc hb hpc hq hF₁ hG hH
  have hH' := hH.metricAt
  rw [← hF.coord_map hc.toValid hpc] at hH'
  obtain ⟨hr, hk⟩ := hc.thick.curvature_pull (hc.maps hpc) hF.reg hG.metricAt hH' he
  unfold riemann ricci
  dsimp only
  rw [hr, hk, hF.coord_map hc.toValid hpc, ← Arr4.pull_mm, ← Mat.pull_mm,
    (hf.map.of_le (one_le_step 1)).jac_square hg.good hN hc hb hpc hq hF₁,
    Arr4.pull_mm, Mat.pull_mm]
  exact ⟨rfl, rfl⟩

section
variable (hg : M.GoodMetric 2 g) (hc : M.IsChart 2 c) (hp : p ∈ c.dom)
  (hG : c.RepMetricAt 2 g (c.coord p) G)
include hg hc hp hG

-- begin internal

private theorem curvature_chart :
    M.riemann g p = (riem G (c.coord p)).pull (c.jac p) ∧
    M.ricci g p = (ric G (c.coord p)).pull (c.jac p) := by
  have hi := (hg.good.of_le le_self_add).metricIsoAt_id g (hc.mem hp)
  have h := hi.curvature_to_chart hg hg.good hc (hc.mem hp) hp hG
  rwa [diff_id hg.good (hc.mem hp), Arr4.pull_one, Mat.pull_one] at h

-- end internal

theorem GoodMetric.riemann_chart :
    M.riemann g p = (riem G (c.coord p)).pull (c.jac p) := /-impl-/
  (curvature_chart hg hc hp hG).1

theorem GoodMetric.ricci_chart :
    M.ricci g p = (ric G (c.coord p)).pull (c.jac p) := /-impl-/
  (curvature_chart hg hc hp hG).2

end

theorem GoodMetric.metric_ricci_chart (hg : M.GoodMetric 2 g) (hc : M.IsChart 2 c) (hx : x ∈ c.box)
    (hG : c.RepMetricAt 2 g x G) :
    c.metric (M.ricci g) x = ric G x := /-impl-/ by
  obtain ⟨p, hp, rfl⟩ := hc.surj hx
  rw [hc.metric_coord hp, hg.ricci_chart hc hp hG, Mat.pull_inv_cancel _ (hc.det _ hp)]

theorem GoodMetric.metric_ricci (hg : M.GoodMetric (k+2) g) :
    M.Metric k (M.ricci g) := /-impl-/ by
  intro c hc
  have h₂ : 2 ≤ k+2 := le_add_self
  have hC := hg.good.isChart hc
  have hG := hg.repMetric hC
  have hr : COn k (ric (c.repMetric (k+2) g)) c.box :=
    fun _ hx => ric_reg (hG.metricAt hx).reg (hG.metricAt hx).det
  exact hr.cNear.congr fun _ hx => (hg.of_le h₂).metric_ricci_chart
    (hC.of_le (h₂.trans le_self_add)) hx ((hG.of_le h₂).repAt hx)

theorem MetricIsoAt.riemann_pull (hf : M.MetricIsoAt N g h f p)
    (hg : M.GoodMetric 2 g) (hh : N.GoodMetric 2 h) (hp : p ∈ M.pts) :
    M.riemann g p = (N.riemann h (f p)).pull (M.diff N f p) := /-impl-/ by
  obtain ⟨hb, hq, hH⟩ := hh.preferred_chart (hf.map.mem_pts hp)
  exact (hf.curvature_to_chart hg hh.good (hb.of_le le_self_add) hp hq hH).1

theorem MetricIsoAt.ricci_pull (hf : M.MetricIsoAt N g h f p)
    (hg : M.GoodMetric 2 g) (hh : N.GoodMetric 2 h) (hp : p ∈ M.pts) :
    M.ricci g p = (N.ricci h (f p)).pull (M.diff N f p) := /-impl-/ by
  obtain ⟨hb, hq, hH⟩ := hh.preferred_chart (hf.map.mem_pts hp)
  exact (hf.curvature_to_chart hg hh.good (hb.of_le le_self_add) hp hq hH).2

end Atlas

namespace ST

variable {S T : ST} {k m i j : ℕ∞}
  {p : S} {f : S → T} {c : Chart 4 S}
  {G : X 4 → Mat 4} {τ : X 4 → X 4}
  {x : X 4} {s : Set (X 4)} {D : Set S}

variable {Λ : ℝ}

/-! ## Chart formulas -/

section
variable (hs : S.Regular 2) (hc : S.IsChart 2 c) (hp : p ∈ c.dom)
  (hG : c.RepMetricAt 2 S.g (c.coord p) G)
include hs hc hp hG

/-- Curvature computed with any regular metric representative in a C² chart. -/
theorem Regular.riem_chart :
    S.riem p = (StableAttractors.riem G (c.coord p)).pull (c.jac p) := /-impl-/
  hs.goodMetric.riemann_chart hc hp hG

theorem Regular.ric_chart :
    S.ric p = (StableAttractors.ric G (c.coord p)).pull (c.jac p) := /-impl-/
  hs.goodMetric.ricci_chart hc hp hG

theorem Regular.kretsch_chart :
    S.kretsch p = StableAttractors.kretsch G (c.coord p) := /-impl-/ by
  rw [kretsch, hs.riem_chart hc hp hG, ← hG.pull hc.toValid hp]
  exact Mat.pair4_pull _ _ _ (hc.det _ hp)

end

theorem Regular.vacuum_chart (hs : S.Regular 2) (hc : S.IsChart 2 c) (hx : x ∈ c.box)
    (hG : c.RepMetricAt 2 S.g x G) :
    S.ric (c.pt x) = Λ • S.g (c.pt x) ↔ StableAttractors.ric G x = Λ • G x := /-impl-/ by
  obtain ⟨p, hp, rfl⟩ := hc.surj hx
  rw [hc.left hp, hs.ric_chart hc hp hG, ← hG.pull hc.toValid hp, ← Mat.smul_pull]
  exact (Mat.pull_injective (hc.det _ hp)).eq_iff

theorem Vacuum.chart (hv : S.Vacuum Λ) (hs : S.Regular 2) (hc : S.IsChart 2 c) (hx : x ∈ c.box)
    (hG : c.RepMetricAt 2 S.g x G) :
    StableAttractors.ric G x = Λ • G x := /-impl-/
  (hs.vacuum_chart hc hx hG).mp (hv _ (hc.pt_mem hx))

section
variable (hs : (coord s G τ).Regular 2) (hx : x ∈ s) (hG : MetricAt 2 G x)
include hs hx hG

theorem Regular.riem_coord :
    (coord s G τ).riem x = StableAttractors.riem G x := /-impl-/ by
  simpa using hs.riem_chart ((hs.good.of_le le_self_add).isChart Atlas.euclid_mem)
    hx (Chart.repMetricAt_euclid hG)

theorem Regular.ric_coord :
    (coord s G τ).ric x = StableAttractors.ric G x := /-impl-/ by
  simpa using hs.ric_chart ((hs.good.of_le le_self_add).isChart Atlas.euclid_mem)
    hx (Chart.repMetricAt_euclid hG)

theorem Regular.kretsch_coord :
    (coord s G τ).kretsch x = StableAttractors.kretsch G x := /-impl-/ by
  simpa only [Chart.euclid_coord, id_eq] using
    hs.kretsch_chart ((hs.good.of_le le_self_add).isChart Atlas.euclid_mem)
      hx (Chart.repMetricAt_euclid hG)

end

theorem Regular.vacuum_coord (hs : (coord s G τ).Regular 2) (hG : ∀ x ∈ s, MetricAt 2 G x) :
    (coord s G τ).Vacuum Λ ↔ ∀ x ∈ s, StableAttractors.ric G x = Λ • G x := /-impl-/
  forall₂_congr fun _ hx => by rw [hs.ric_coord hx (hG _ hx)]

/-! ## Continuity -/

theorem Regular.metric_ric (hs : S.Regular (k+2)) :
    S.Metric k S.ric := /-impl-/
  hs.goodMetric.metric_ricci

theorem Regular.func_kretsch (hs : S.Regular (k+2)) :
    S.Func k S.kretsch := /-impl-/ by
  refine (Atlas.func_iff hs.good).mpr fun c hc => ?_
  have hC := hs.good.isChart hc
  have hG := hs.repMetric hC
  have hr : COn k (StableAttractors.kretsch (c.repMetric (k+2) S.g)) c.box :=
    fun _ hx => kretsch_reg (hG.metricAt hx).reg (hG.metricAt hx).det
  refine hr.cNear.congr (hC.bij.forall.mpr fun q hq => ?_)
  have h₂ : 2 ≤ k+2 := le_add_self
  rw [Function.comp_apply, hC.left hq]
  exact (hs.of_le h₂).kretsch_chart (hC.of_le (h₂.trans le_self_add)) hq
    ((hG.of_le h₂).repAt (hC.maps hq))

theorem Regular.continuousOn_kretsch (hs : S.Regular 2) :
    ContinuousOn S.kretsch S.pts := /-impl-/
  (hs.func_kretsch (k := 0)).continuousOn hs.good

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.Metric.frequently_eq {d} {M : Atlas d} {p : M}
    {g h : M → Mat d} (hg : M.Metric i g) (hh : M.Metric j h)
    (hM : M.Good m) (hp : p ∈ M.pts) (he : ∃ᶠ q in 𝓝[M.pts] p, g q = h q) :
    g p = h p := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hM.cover p hp
  have v := hM.valid hc
  have hg' := ((hg _ hc).continuousOn _ (v.maps hp)).tendsto.comp (v.coord_tendsto hp)
  have hh' := ((hh _ hc).continuousOn _ (v.maps hp)).tendsto.comp (v.coord_tendsto hp)
  rw [← v.pull_metric hp g, ← v.pull_metric hp h]
  congr 1
  refine tendsto_nhds_unique_of_frequently_eq hg' hh' (he.mp ?_)
  filter_upwards [v.dom_mem hp] with q hq he
  rw [Function.comp_apply, Function.comp_apply, v.metric_coord hq, v.metric_coord hq, he]

theorem Regular.ric_eq_of_frequently (hs : S.Regular 2) (hp : p ∈ S.pts)
    (h : ∃ᶠ q in 𝓝[S.pts] p, S.ric q = Λ • S.g q) :
    S.ric p = Λ • S.g p := /-impl-/
  (hs.metric_ric (k := 0)).frequently_eq
    (hs.metric.func_smul (Atlas.func_const (v := Λ)) hs.good) hs.good hp h

/-- Check vacuum only at interior points. -/
theorem vacuum_of_interior (hs : S.Regular 2)
    (h : ∀ p, S.Interior p → S.ric p = Λ • S.g p) :
    S.Vacuum Λ := /-impl-/
  fun _ hp => hs.ric_eq_of_frequently hp ((hs.good.frequently_interior hp).mono h)

/-! ## Isometry invariance -/

section
variable (hf : S.MetricIsoAt T.toAtlas S.g T.g f p)
  (hs : S.Regular 2) (ht : T.Regular 2) (hp : p ∈ S.pts)
include hf hs ht hp

/-- Curvature naturality for an isometry. No orientation assumption. -/
theorem riem_map :
    S.riem p = (T.riem (f p)).pull (S.diff T.toAtlas f p) := /-impl-/
  hf.riemann_pull hs.goodMetric ht.goodMetric hp

theorem ric_map :
    S.ric p = (T.ric (f p)).pull (S.diff T.toAtlas f p) := /-impl-/
  hf.ricci_pull hs.goodMetric ht.goodMetric hp

theorem kretsch_map :
    S.kretsch p = T.kretsch (f p) := /-impl-/ by
  rw [kretsch, riem_map hf hs ht hp, ← hf.eq hp]
  exact Mat.pair4_pull _ _ _ (hf.det hs.goodMetric hp)

theorem vacuum_map :
    S.ric p = Λ • S.g p ↔ T.ric (f p) = Λ • T.g (f p) := /-impl-/ by
  rw [ric_map hf hs ht hp, ← hf.eq hp, ← Mat.smul_pull]
  exact (Mat.pull_injective (hf.det hs.goodMetric hp)).eq_iff

end

section
variable (hf : S.IsoAt T f p) (hs : S.Regular 2) (ht : T.Regular 2) (hp : p ∈ S.pts)
include hf hs ht hp

theorem IsoAt.riem_pull :
    S.riem p = (T.riem (f p)).pull (S.diff T.toAtlas f p) := /-impl-/
  riem_map hf.metricIsoAt hs ht hp

theorem IsoAt.ric_pull :
    S.ric p = (T.ric (f p)).pull (S.diff T.toAtlas f p) := /-impl-/
  ric_map hf.metricIsoAt hs ht hp

theorem IsoAt.kretsch :
    S.kretsch p = T.kretsch (f p) := /-impl-/
  kretsch_map hf.metricIsoAt hs ht hp

theorem IsoAt.vacuum_iff :
    S.ric p = Λ • S.g p ↔ T.ric (f p) = Λ • T.g (f p) := /-impl-/
  vacuum_map hf.metricIsoAt hs ht hp

end

theorem Vacuum.of_iso (hv : T.Vacuum Λ) (hf : S.Iso T f) (hs : S.Regular 2) (ht : T.Regular 2) :
    S.Vacuum Λ := /-impl-/
  fun _ hp => ((hf.isoAt hp).vacuum_iff hs ht hp).mpr (hv _ (hf.map.maps hp))

theorem Iso.vacuum_iff (hf : S.Iso T f) (hs : S.Regular 2) (ht : T.Regular 2)
    (ho : SurjOn f S.pts T.pts) :
    S.Vacuum Λ ↔ T.Vacuum Λ := /-impl-/ by
  refine ⟨fun hv q hq => ?_, fun hv => hv.of_iso hf hs ht⟩
  obtain ⟨p, hp, rfl⟩ := ho hq
  exact ((hf.isoAt hp).vacuum_iff hs ht hp).mp (hv p hp)

/-! ## Restrictions -/

theorem Regular.riem_sub (hs : S.Regular 2) (hD : S.ThickSub D) (hp : p ∈ (S.sub D).pts) :
    (S.sub D).riem p = S.riem p := /-impl-/ by
  have hi := ((hs.of_le (one_le_step 1)).isoEmb_incl hD).isoAt hp
  rw [hi.riem_pull (hs.sub hD) hs hp, Atlas.diff_incl hs.good hD hp, Arr4.pull_one]
  rfl

theorem Regular.ric_sub (hs : S.Regular 2) (hD : S.ThickSub D) (hp : p ∈ (S.sub D).pts) :
    (S.sub D).ric p = S.ric p := /-impl-/ by
  have hi := ((hs.of_le (one_le_step 1)).isoEmb_incl hD).isoAt hp
  rw [hi.ric_pull (hs.sub hD) hs hp, Atlas.diff_incl hs.good hD hp, Mat.pull_one]
  rfl

theorem Regular.kretsch_sub (hs : S.Regular 2) (hD : S.ThickSub D) (hp : p ∈ (S.sub D).pts) :
    (S.sub D).kretsch p = S.kretsch p := /-impl-/
  (((hs.of_le (one_le_step 1)).isoEmb_incl hD).isoAt hp).kretsch (hs.sub hD) hs hp

theorem Vacuum.sub (hv : S.Vacuum Λ) (hs : S.Regular 2) (hD : S.ThickSub D) :
    (S.sub D).Vacuum Λ := /-impl-/
  hv.of_iso ((hs.of_le (one_le_step 1)).isoEmb_incl hD).iso (hs.sub hD) hs

theorem Vacuum.rev (hv : S.Vacuum Λ) : S.rev.Vacuum Λ := hv

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
