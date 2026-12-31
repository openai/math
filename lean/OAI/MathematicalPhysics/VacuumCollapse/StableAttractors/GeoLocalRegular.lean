module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoLocalLevel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLGeom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTConnection -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore

-- internal

/-!
# Compatibility toolkit for high regularity

On the interior, regularity level transfers across an isometry.
Chart transitions have the requisite regularity by Christoffel
bootstrap (hence `Level` follows from its first clause alone; we
don't even need the hypothesis on J in `Level.of_cover`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive -- internal

noncomputable section

open Set Filter Topology

-- begin internal

section
namespace Loc
open StableAttractors.ST Atlas

/-! ## Moving high regularity through local isometries -/

section
variable {J : ℕ∞} {S T : ST} {p : S} {u : Set (X 4)}

theorem level_chart_of_iso (hs : S.Regular 40) (hp : S.Interior p)
    {g : X 4 → Mat 4} {τ : X 4 → X 4} (ht : (coord u g τ).Regular 40)
    {f : S → X 4} (hf : S.IsoAt (coord u g τ) f p)
    (hl : HLAt J g (f p)) :
    ∃ c, S.LevelChart J c ∧ p ∈ c.dom ∧ c.coord = f := by
  have hr := hf.reg_interior hs ht hp
  have hin : Function.Injective (S.deriv f p) := by
    intro v w hv
    apply Mat.mv_injective (hf.det hs hp.1)
    simp only [coord, diff_to_euclid (show f p ∈ u from hr.mem_pts hp.1)]
    exact hv
  obtain ⟨c, hc, hcp, rfl⟩ := ((mapAt_to_euclid hs.good hp.1).mp hr).2.exists_chart
    hs.good (by decide) hp.1 hin
  have bo := mem_interior_iff_mem_nhds.mp ((hc.interior_iff hs.good hcp).mp hp)
  have high : HLAt J (c.metric S.g) (c.coord p) := by
    refine hl.congr ?_
    rw [← nhdsWithin_eq_nhds.mpr bo]
    filter_upwards [self_mem_nhdsWithin, (hc.eventually_iff hcp).mp <|
      hf.eventually (hs.of_le (by decide)) (ht.of_le (by decide)) hp.1]
      with y hy hi
    have hq := hc.inv_maps hy
    have hm := hc.mem hq
    have hj : S.diff (euclid u) c.coord (c.pt y) = c.jac (c.pt y) := by
      apply Mat.ext_mv
      intro v
      exact (diff_to_euclid (hi.map.mem_pts hm) v).trans (hc.deriv_coord hs.good hq v)
    have e := hi.eq hm
    change (g _).pull (S.diff (euclid u) _ _) = _ at e
    rw [hj] at e
    rw [← hc.right hy]
    exact Mat.pull_injective (hc.det _ hq) ((hc.pull_metric hq S.g).trans e.symm)
  obtain ⟨s, hsub, ho, hsp⟩ := mem_nhds_iff.mp (inter_mem bo high.eventually)
  refine ⟨c.inner s, ⟨hc.inner hs.good (relOpen_inter ho), ?_, fun y hy => (hsub hy.2).2⟩,
    ⟨hcp, hsp⟩, rfl⟩
  change IsOpen (c.box ∩ s)
  rwa [inter_eq_self_of_subset_right (fun _ hy => (hsub hy).1)]

theorem level_of_iso (hs : S.Regular 40) (ht : T.Regular 40)
    (hp : S.Interior p) {f : S → T} (hf : S.IsoAt T f p)
    (h : T.LevelAt J (f p)) : S.LevelAt J p := by
  obtain ⟨c, hc, hcp⟩ := h
  have hr := ht.chart hc.chart
  have hi := (ht.isoAt_coord (hc.chart.of_le (by decide)) hcp).comp hf hs ht hr hp.1
  obtain ⟨b, hb, hbp, _⟩ := level_chart_of_iso hs hp hr hi (hc.reg _ (hc.chart.maps hcp))
  exact ⟨b, hb, hbp⟩

end

/-! ## Chart germs at interior points -/

variable {S : ST} {J : ℕ∞} {p : S} {c b : Chart 4 S}

structure Patch (S : ST) (c : Chart 4 S) (p : S) : Prop extends S.IsChart 41 c where
  reg : S.Regular 40
  interior : S.Interior p
  dom : p ∈ c.dom

namespace Patch

theorem box (h : Patch S c p) : c.box ∈ 𝓝 (c.coord p) :=
  mem_interior_iff_mem_nhds.mp ((h.interior_iff h.reg.good h.dom).mp h.interior)

theorem eq (h : Patch S c p) : c.pt (c.coord p) = p := h.left h.dom

theorem metric (h : Patch S c p) : MetricAt 40 (c.metric S.g) (c.coord p) :=
  (h.reg.rep_interior h.toIsChart h.dom h.interior).metricAt

theorem tendsto (h : Patch S c p) : Tendsto c.pt (𝓝 (c.coord p)) (𝓝[S.pts] p) := by
  rw [← nhdsWithin_eq_nhds.mpr h.box]
  exact h.pt_tendsto' h.dom

theorem trans (h : Patch S c p) (g : Patch S b p) :
    CAt 41 (b.coord ∘ c.pt) (c.coord p) :=
  (h.compat g.toIsChart h.reg.good p h.dom g.dom).1.cAt h.box

theorem eventually (h : Patch S c p) : ∀ᶠ q in 𝓝[S.pts] p, Patch S c q := by
  filter_upwards [h.interior.eventually h.reg.good, h.dom_mem h.dom] with _ hi hd
  exact ⟨h.toIsChart, h.reg, hi, hd⟩

theorem pull (h : Patch S c p) (g : Patch S b p) :
    pullMetric (b.coord ∘ c.pt) (b.metric S.g) =ᶠ[𝓝 (c.coord p)] c.metric S.g := by
  have compat := h.compat g.toIsChart h.reg.good
  filter_upwards [h.box, h.tendsto (g.dom_mem g.dom), (h.trans g).ev (by decide)] with x hx hb r
  have overlap : x ∈ c.overlap b := ⟨hx, hb⟩
  rw [pullMetric, ← eJac_of_cAt h.thick hx (r.lower (by decide)),
    compat.jac_box h.toValid overlap]
  exact (h.metric_trans g.toValid overlap S.g).symm

theorem change_high (h : Patch S c p) (g : Patch S b p) (hJ : 100 ≤ J)
    (hg : HLAt J (b.metric S.g) (b.coord p))
    (ht : HLAt (J+1) (c.coord ∘ b.pt) (b.coord p)) :
    HLAt J (c.metric S.g) (c.coord p) := by
  have hj : ((4 : ℕ) : ℕ∞) + 4 ≤ J := le_trans (by decide) hJ
  let F := b.coord ∘ c.pt
  have he : F (c.coord p) = b.coord p := congrArg _ h.eq
  rw [← he] at hg ht
  have hf : HLAt (J+1) F (c.coord p) := by
    refine hlAt_of_inverse hj ((h.trans g).lower (by decide)) ht ?_
    filter_upwards [h.tendsto.eventually g.eventually, h.box] with x hx hx'
    simp only [F, Function.comp_apply, hx.eq, h.right hx', id_eq]
  have pull := h.pull g
  exact (hg.pullMetric hf hj (det_of_pullMetric h.metric.det pull.eq_of_nhds)).congr pull.symm

end Patch

theorem patch (hs : S.Regular 40) (hc : S.LevelChart J c) (hp : p ∈ c.dom) :
    Patch S c p := by
  refine ⟨hc.chart, hs, (hc.chart.interior_iff hs.good hp).mpr ?_, hp⟩
  rw [hc.open_box.interior_eq]
  exact hc.chart.maps hp

theorem transition (hs : S.Regular 40) (hc : S.LevelChart J c) (hb : S.LevelChart J b)
    (p) (hcp : p ∈ c.dom) (hbp : p ∈ b.dom) :
    HLAt (J+1) (b.coord ∘ c.pt) (c.coord p) := by
  have h := patch hs hc hcp
  have g := patch hs hb hbp
  refine hlAt_of_isometry ((h.trans g).lower (by decide)) (h.metric.lower (by decide))
    ?_ (hc.reg _ (h.maps hcp)) ?_ (h.pull g)
  · rw [Function.comp_apply, h.eq]
    exact g.metric.lower (by decide)
  · rw [Function.comp_apply, h.eq]
    exact hb.reg _ (g.maps hbp)

end Loc
end

-- end internal

/-! ## API -/

public section
namespace ST

open Atlas Loc -- internal

variable {J : ℕ∞} {S T : ST} {p : S}

theorem LevelAt.eventually (h : S.LevelAt J p) :
    ∀ᶠ q in 𝓝[S.pts] p, S.LevelAt J q := by
  obtain ⟨c, hc, hp⟩ := h
  exact mem_of_superset (hc.chart.isOpen.2 p hp) fun _ hq => ⟨c, hc, hq⟩

/-- Christoffel bootstrap for transitions. -/
theorem Level.of_cover (_hJ : 100 ≤ J) (hS : S.Regular 40)
    (hc : ∀ p ∈ S.pts, S.LevelAt J p) :
    S.Level J := /-impl-/ by
  exact ⟨hc, fun _ _ => Loc.transition hS⟩

theorem levelAt_iff_of_isoAt (hS : S.Regular 40) (hT : T.Regular 40)
    (hp : S.Interior p) {f : S → T} (hf : S.IsoAt T f p) :
    S.LevelAt J p ↔ T.LevelAt J (f p) := /-impl-/ by
  refine ⟨fun h => ?_, level_of_iso hS hT hp hf⟩
  obtain ⟨r, hr, he, _⟩ := hf.exists_inverse hS (hT.of_le (by decide)) hp.1 (hf.onto hS hT hp)
  exact level_of_iso hT hS (hf.interior hS hT hp) hr
    ((show r (f p) = p from he.eq_of_nhdsWithin hp.1).symm ▸ h)

/-- A level parameterization gives a level chart. -/
theorem levelChart_of_coordIso {u : Set (X 4)} {g : X 4 → Mat 4} {τ : X 4 → X 4}
    (hT : T.Regular 40) (hg : (coord u g τ).Regular 40)
    {x : X 4} (hx : x ∈ interior u) {f : X 4 → T} (hf : (coord u g τ).IsoAt T f x)
    (hl : HLAt J g x) :
    ∃ c, T.LevelChart J c ∧ f x ∈ c.dom ∧ (c.coord ∘ f) =ᶠ[𝓝 x] id := /-impl-/ by
  have hi := interior_euclid.mpr hx
  obtain ⟨r, hr, he, _⟩ := hf.exists_inverse hg (hT.of_le (by decide)) hi.1 (hf.onto hg hT hi)
  have e : r (f x) = x := he.eq_of_nhdsWithin hi.1
  obtain ⟨c, hc, hx', rfl⟩ := level_chart_of_iso hT (hf.interior hg hT hi) hg hr (e.symm ▸ hl)
  exact ⟨c, hc, hx', (nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)).symm ▸ he⟩

end ST

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
