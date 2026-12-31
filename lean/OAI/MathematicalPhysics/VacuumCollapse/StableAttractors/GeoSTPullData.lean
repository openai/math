module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRep
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRepresentative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Pairs of covariant 2-tensors in dimension three

Components (`Chart.data`), pullback (`Atlas.pullData`), comparison to
coordinate pullback (`CData.pull`). Use `CData.eval` for both tensors
at a point.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology
set_option autoImplicit false

namespace Chart

variable {P : Type}

/-- Components of a data pair in a chart. -/
abbrev data (c : Chart 3 P) (v : CData P) : CData (X 3) :=
  (c.metric v.1, c.metric v.2)

variable {c : Chart 3 P} {x : X 3} {v w : CData P}

theorem data_congr (h : v.eval (c.pt x) = w.eval (c.pt x)) :
    (c.data v).eval x = (c.data w).eval x := /-impl-/ by
  simp only [CData.eval, Prod.mk.injEq] at h
  simp only [CData.eval, metric, h.1, h.2]

theorem Valid.data_inj [TopologicalSpace P] {s : Set P} (hc : c.Valid s) (hx : x ∈ c.box) :
    (c.data v).eval x = (c.data w).eval x ↔ v.eval (c.pt x) = w.eval (c.pt x) := /-impl-/ by
  simp only [CData.eval, metric, Prod.mk.injEq,
    (Mat.pull_injective (hc.det_inv (hc.inv_maps hx))).eq_iff]

theorem data_euclid (s : Set (X 3)) (v : CData (X 3)) :
    (euclid s).data v = v := /-impl-/ by
  simp [data]

end Chart

namespace Atlas
variable {M N L : Atlas 3} {p : M}
  {f f' : M → N} {g : N → L} {c : Chart 3 M} {b : Chart 3 N}
  {v w : CData N}
  {m n l i j : ℕ∞}

theorem pullData_congr (h : v.eval (f p) = w.eval (f p)) :
    (M.pullData N f v).eval p = (M.pullData N f w).eval p := /-impl-/ by
  simp only [CData.eval, Prod.mk.injEq] at h
  simp only [CData.eval, pullData, pull, h.1, h.2]

theorem pullData_inj (hd : (M.diff N f p).det ≠ 0) :
    (M.pullData N f v).eval p = (M.pullData N f w).eval p ↔
      v.eval (f p) = w.eval (f p) := /-impl-/ by
  simp only [CData.eval, pullData, pull, Prod.mk.injEq, (Mat.pull_injective hd).eq_iff]

theorem pullData_congr_map (hM : M.Good m) (hp : p ∈ M.pts)
    (he : f =ᶠ[𝓝[M.pts] p] f') :
    (M.pullData N f v).eval p = (M.pullData N f' v).eval p := /-impl-/
  Prod.ext (pull_congr hM hp he _) (pull_congr hM hp he _)

theorem pullData_id (hM : M.Good m) (hp : p ∈ M.pts) (v : CData M) :
    (M.pullData M id v).eval p = v.eval p := /-impl-/
  Prod.ext (pull_id hM hp _) (pull_id hM hp _)

theorem MapAt.pullData_comp (hg : N.MapAt L 1 g (f p)) (hf : M.MapAt N 1 f p)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l)
    (hp : p ∈ M.pts) (v : CData L) :
    (M.pullData L (g ∘ f) v).eval p =
      (M.pullData N f (N.pullData L g v)).eval p := /-impl-/
  Prod.ext (hg.pull_comp hf hM hN hL hp _) (hg.pull_comp hf hM hN hL hp _)

theorem MapAt.pullData_chart (hf : M.MapAt N 1 f p)
    (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b)
    (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    {F} (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F) (v : CData N) :
    (c.data (M.pullData N f v)).eval (c.coord p) =
      ((b.data v).pull F).eval (c.coord p) := /-impl-/ by
  simp only [CData.eval, CData.pull, pullData, pullMetric, hF.coord_map hc.toValid hp,
    hf.pull_chart hM hN hc hb hp hq, hF.eJac_eq hc.thick (hc.maps hp)]

theorem IsChart.pullData_pt (hb : N.IsChart j b) (hN : N.Good n)
    {x} (hx : x ∈ b.box) (v : CData N) :
    ((euclid b.box).pullData N b.pt v).eval x = (b.data v).eval x := /-impl-/ by
  simp only [CData.eval, pullData, pull, hb.diff_pt hN hx, Chart.metric]

theorem pullData_euclid {s t : Set (X 3)} {x : X 3} {F : X 3 → X 3}
    (hs : Thick s) (hx : x ∈ s) (hx' : F x ∈ t)
    (hF : CAt 1 F x) (v : CData (X 3)) :
    ((euclid s).pullData (euclid t) F v).eval x = (v.pull F).eval x := /-impl-/ by
  simp only [CData.eval, CData.pull, pullData, pullMetric, pull,
    diff_euclid hx hx', eJac_of_cAt hs hx hF]

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
