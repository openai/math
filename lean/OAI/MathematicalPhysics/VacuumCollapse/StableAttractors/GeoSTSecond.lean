module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTConnection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorGauss

-- internal

/-!
# Hessian and second form

Chart formulas and naturality at thick boundaries, using representatives
and density to identify derivatives. No immersion hypothesis. Use second
form with normal argument (not necessarily unit); the orthogonality is
critical for independence of the choice of chart on the source.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

/-! ## Hessian -/

namespace Atlas

variable {d : ℕ} {m n : ℕ∞}
  {M : Atlas d} {N : Atlas d}
  {p : M} {c : Chart d M} {b : Chart d N}
  {g : M → Mat d} {h : N → Mat d}
  {G : X d → Mat d} {H : X d → Mat d}
  {r : M → ℝ} {R : X d → ℝ}
  {f : M → N}
  {x : X d} {s : Set (X d)}

theorem hessian_congr (hM : M.Good m) (hp : p ∈ M.pts) {r' : M → ℝ}
    (e : r =ᶠ[𝓝[M.pts] p] r') :
    M.hessian g r p = M.hessian g r' p := /-impl-/ by
  have he := e.comp_tendsto ((hM.chart_valid hp).pt_tendsto' (hM.chart_dom hp))
  unfold hessian
  dsimp only
  rw [localExt_congr he]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thick.hess_eq (hs : Thick s) (hx : x ∈ s)
    {R R' : X d → ℝ} (hG : MetricAt 1 G x) (hH : MetricAt 1 H x)
    (hR : CAt 2 R x) (hR' : CAt 2 R' x)
    (hg : G =ᶠ[𝓝[s] x] H) (hr : R =ᶠ[𝓝[s] x] R') :
    hess G R x = hess H R' x := /-impl-/
  congr_boundary (hs hx) (hg.and hr)
    (fun _ h => hess_congr (h.mono fun _ hy => hy.1) (h.mono fun _ hy => hy.2))
    (hess_reg (k := 0) hG.reg hG.det hR).continuousAt
    (hess_reg (k := 0) hH.reg hH.det hR').continuousAt

/-- Hessian of pulled scalar in terms of any target chart. This gives both
the chart formula (identity isometry) and the isometry law (chosen chart). -/
theorem MetricIsoAt.hessian_to_chart (hf : M.MetricIsoAt N g h f p)
    (hg : M.GoodMetric 1 g) (hN : N.Good n)
    (hb : N.IsChart 2 b) (hp : p ∈ M.pts) (hq : f p ∈ b.dom)
    (hH : b.RepMetricAt 1 h (b.coord (f p)) H)
    {r : N → ℝ} (hR : RepAt 2 (r ∘ b.pt) b.box (b.coord (f p)) R) :
    M.hessian g (r ∘ f) p =
      ((hess H R (b.coord (f p))).pull (b.jac (f p))).pull (M.diff N f p) := /-impl-/ by
  obtain ⟨hc, hpc, hG⟩ := hg.preferred_chart hp
  obtain ⟨F, hF⟩ := hf.map.exists_rep hg.good hN hc hb hpc hq
  have hF₁ := hF.of_le (one_le_step 1)
  have he := hf.pull_rep hg.good hN hc hb hpc hq hF₁ hG hH
  have hd := hf.det_chart hg hN hc hb hpc hq hF₁
  have hH' := hH.metricAt
  have hR' := hR.reg
  have he' := hF.coord_map hc.toValid hpc
  rw [← he'] at hH' hR'
  have hRF := hf.map.comp_rep_func hc.toValid hb.toValid hpc hq hF hR
  -- Change representatives in definition to pulled-back ones.
  -- Then use ordinary Euclidean naturality.
  unfold hessian
  dsimp only
  rw [hc.thick.hess_eq (hc.maps hpc) hG.metricAt (hH'.pull hF.reg hd) hRF.localExt.reg
      hRF.reg he.symm (hRF.localExt.eq.trans hRF.eq.symm),
    hess_pull hH' hR' hF.reg hd, he', ← Mat.pull_mm,
    (hf.map.of_le (one_le_step 1)).jac_square hg.good hN hc hb hpc hq hF₁, Mat.pull_mm]

theorem GoodMetric.hessian_chart (hg : M.GoodMetric 1 g) (hc : M.IsChart 2 c) (hp : p ∈ c.dom)
    (hG : c.RepMetricAt 1 g (c.coord p) G)
    (hR : RepAt 2 (r ∘ c.pt) c.box (c.coord p) R) :
    M.hessian g r p = (hess G R (c.coord p)).pull (c.jac p) := /-impl-/ by
  have h := (hg.good.metricIsoAt_id g (hc.mem hp)).hessian_to_chart hg hg.good hc
    (hc.mem hp) hp hG hR
  rwa [diff_id hg.good (hc.mem hp), Mat.pull_one] at h

theorem MetricIsoAt.hessian_pull (hf : M.MetricIsoAt N g h f p)
    (hg : M.GoodMetric 1 g) (hh : N.GoodMetric 1 h) (hp : p ∈ M.pts)
    {r : N → ℝ} (hr : N.FuncAt 2 r (f p)) :
    M.hessian g (r ∘ f) p =
      (N.hessian h r (f p)).pull (M.diff N f p) := /-impl-/ by
  have hq := hf.map.mem_pts hp
  obtain ⟨hb, hqb, hH⟩ := hh.preferred_chart hq
  exact hf.hessian_to_chart hg hh.good hb hp hqb hH
    ((hr (hh.good.chart_mem hq) hqb).localExt (hb.maps hqb))

end Atlas

/-! ## Second form -/

namespace Atlas

variable {d e : ℕ} {k m n i j : ℕ∞}
  {M : Atlas d} {N : Atlas e}
  {p : M} {c : Chart d M} {b : Chart e N}
  {h : N → Mat e} {H : X e → Mat e}
  {f : M → N} {F : X d → X e}
  {x : X d} {s : Set (X d)}

variable {v : X e}

theorem second_congr (hM : M.Good m) (hp : p ∈ M.pts) {f' : M → N}
    (he : f =ᶠ[𝓝[M.pts] p] f') :
    M.second N h f p v = M.second N h f' p v := /-impl-/ by
  have he' := he.comp_tendsto ((hM.chart_valid hp).pt_tendsto' (hM.chart_dom hp))
  unfold second
  dsimp only
  rw [he.self_of_nhdsWithin hp]
  congr 2
  exact localExt_congr (he'.fun_comp _) _

theorem second_smul (a : ℝ) :
    M.second N h f p (a • v) = a • M.second N h f p v := /-impl-/ by
  have he (x : X d) (F : X d → X e) H n :
      StableAttractors.second F H x (a • n) = a • StableAttractors.second F H x n := by
    ext i j
    simp [StableAttractors.second, Mat.bil_smul_left]
  unfold second
  dsimp only
  rw [Mat.mv_smul, he, Mat.smul_pull]

theorem second_neg :
    M.second N h f p (-v) = -M.second N h f p v := /-impl-/ by
  simpa using second_smul (p := p) (v := v) (f := f) (h := h) (-1)

/-- Normality in coordinates. -/
theorem MapAt.normal_chart_iff (hf : M.MapAt N 1 f p) (hM : M.Good m) (hN : N.Good n)
    (hc : M.IsChart i c) (hb : N.IsChart j b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 1 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hH : b.RepMetricAt k h (b.coord (f p)) H) :
    (∀ w, (H (F (c.coord p))).bil ((b.jac (f p)).mv v) ((jac F (c.coord p)).mv w) = 0) ↔
      (∀ w, (h (f p)).bil v ((M.diff N f p).mv w) = 0) := /-impl-/ by
  rw [hF.coord_map hc.toValid hp, ← hH.pull hb.toValid hq,
    (Mat.mv_surjective (hc.det _ hp)).forall]
  refine forall_congr' fun w => ?_
  rw [← Mat.mm_mv, hf.jac_square hM hN hc hb hp hq hF, Mat.mm_mv, Mat.pull_bil]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Thick.second_eq (hs : Thick s) (hx : x ∈ s) {F' : X d → X e}
    (hF : CAt 2 F x) (hF' : CAt 2 F' x) (hH : MetricAt 1 H (F x))
    (he : F =ᶠ[𝓝[s] x] F') (n : X e) :
    StableAttractors.second F H x n = StableAttractors.second F' H x n := /-impl-/ by
  have hH' : MetricAt 1 H (F' x) := (he.self_of_nhdsWithin hx) ▸ hH
  exact congr_boundary (f := fun y => StableAttractors.second F H y n) (g := fun y => StableAttractors.second F' H y n)
    (hs hx) he
    (fun _ h => congrFun (StableAttractors.second_congr h (EventuallyEq.refl ..)) n)
    (second_reg (k := 0) hF hH.reg hH.det (CAt.const n)).continuousAt
    (second_reg (k := 0) hF' hH'.reg hH'.det (CAt.const n)).continuousAt

-- begin internal

section
variable (hf : M.MapAt N 2 f p) (hh : N.GoodMetric 1 h)
  (hc : (M.chart p).Valid M.pts) (hb : N.IsChart 2 b)
  (hp : p ∈ (M.chart p).dom) (hq : f p ∈ b.dom)
  (hF : RepAt 2 (b.coord ∘ f ∘ (M.chart p).pt) (M.chart p).box ((M.chart p).coord p) F)
  (hH : b.RepMetricAt 1 h (b.coord (f p)) H)
include hf hh hc hb hp hq hF hH

/-- Naturality, first step: compute after postcomposition with an isometry.
Source chart still fixed; target chart b (before the isometry), map
representative F and metric representative H arbitrary. -/
private theorem second_post {L : Atlas e} {r : L → Mat e} {u : N → L}
    (hu : N.MetricIsoAt L h r u (f p)) (hr : L.GoodMetric 1 r) :
    M.second L r (u ∘ f) p ((N.diff L u (f p)).mv v) =
      (StableAttractors.second F H ((M.chart p).coord p) ((b.jac (f p)).mv v)).pull ((M.chart p).jac p) := by
  obtain ⟨hd, hqd, hR⟩ := hr.preferred_chart (hu.map.mem_pts (hb.mem hq))
  obtain ⟨U, hU⟩ := hu.map.exists_rep hh.good hr.good hb hd hq hqd
  have hU₁ := hU.of_le (one_le_step 1)
  have hUF := hf.comp_rep hc hb.toValid hp hq hF hU
  -- Replace the map representative in the definition by U ∘ F.
  unfold second
  dsimp only
  have hR' := hR.metricAt
  have hz := hUF.coord_map hc hp
  rw [Function.comp_apply (f := u)] at hz ⊢
  rw [← hz] at hR'
  rw [← hc.thick.second_eq (hc.maps hp) hUF.reg hUF.localExt.reg hR'
    (hUF.eq.trans hUF.localExt.eq.symm)]
  -- Then `second_postcomp` applies by the Christoffel rule.
  have hdet := hu.det_chart hh hr.good hb hd hq hqd hU₁
  have hg := (hu.pull_rep hh.good hr.good hb hd hq hqd hU₁ hH hR).self_of_nhdsWithin (hb.maps hq)
  have hΓ := hu.christ_chart hh.good hr.good hb hd hq hqd hU hH hR
  rw [← hU.coord_map hb.toValid hq] at hΓ
  have he := hF.coord_map hc hp
  rw [← he] at hg hdet hΓ
  rw [← StableAttractors.second_postcomp (by rw [he]; exact hU.reg) hF.reg hdet hg.symm hΓ,
    he, ← Mat.mm_mv (jac U _),
    (hu.map.of_le (one_le_step 1)).jac_square hh.good hr.good hb hd hq hqd hU₁, Mat.mm_mv]

/-- Hence by identity: independence of target data. -/
private theorem second_flex :
    M.second N h f p v =
      (StableAttractors.second F H ((M.chart p).coord p) ((b.jac (f p)).mv v)).pull ((M.chart p).jac p) := by
  have hi := hh.good.metricIsoAt_id h (hb.mem hq)
  have := second_post (v := v) hf hh hc hb hp hq hF hH hi hh
  rwa [diff_id hh.good (hb.mem hq), Mat.one_mv] at this

end

/-- Second step: compute after precomposition with a map, with arbitrary
charts c, b on both sides of f. Now need normality (`hv`). -/
private theorem second_pre {a} {L : Atlas a} {u : L → M} {p : L}
    (hf : M.MapAt N 2 f (u p)) (hu : L.MapAt M 2 u p)
    (hL : L.Good 2) (hM : M.Good 2) (hh : N.GoodMetric 1 h)
    (hc : M.IsChart 2 c) (hb : N.IsChart 2 b)
    (hp : p ∈ L.pts) (hq : u p ∈ c.dom) (hbq : f (u p) ∈ b.dom)
    (hF : RepAt 2 (b.coord ∘ f ∘ c.pt) c.box (c.coord (u p)) F)
    (hH : b.RepMetricAt 1 h (b.coord (f (u p))) H)
    (hv : ∀ w, (h (f (u p))).bil v ((M.diff N f (u p)).mv w) = 0) :
    L.second N h (f ∘ u) p v =
      ((StableAttractors.second F H (c.coord (u p)) ((b.jac (f (u p))).mv v)).pull
        (c.jac (u p))).pull (L.diff M u p) := by
  have ho := ((hf.of_le (one_le_step 1)).normal_chart_iff hM hh.good hc hb hq hbq
    (hF.of_le (one_le_step 1)) hH).mpr hv
  have hd := hL.chart_isChart hp
  have hpd := hL.chart_dom hp
  obtain ⟨U, hU⟩ := hu.exists_rep hL hM hd hc hpd hq
  rw [second_flex (hf.comp hu hL hM hh.good hp) hh hd.toValid hb hpd hbq
    (hu.comp_rep hd.toValid hc.toValid hpd hq hU hF) hH]
  have e := hU.coord_map hd.toValid hpd
  rw [← e] at ho
  rw [Function.comp_apply, StableAttractors.second_precomp (by rw [e]; exact hF.reg) hU.reg ho, e]
  rw [← Mat.pull_mm, (hu.of_le (one_le_step 1)).jac_square hL hM hd hc hpd hq
    (hU.of_le (one_le_step 1)), Mat.pull_mm]

-- end internal

/-- Compute second form in charts, with arbitrary representatives. -/
theorem MapAt.second_chart (hf : M.MapAt N 2 f p) (hM : M.Good 2) (hh : N.GoodMetric 1 h)
    (hc : M.IsChart 2 c) (hb : N.IsChart 2 b) (hp : p ∈ c.dom) (hq : f p ∈ b.dom)
    (hF : RepAt 2 (b.coord ∘ f ∘ c.pt) c.box (c.coord p) F)
    (hH : b.RepMetricAt 1 h (b.coord (f p)) H)
    (hv : ∀ w, (h (f p)).bil v ((M.diff N f p).mv w) = 0) :
    M.second N h f p v =
      (StableAttractors.second F H (c.coord p) ((b.jac (f p)).mv v)).pull (c.jac p) := /-impl-/ by
  have hi := hM.map_id.mapAt (hc.mem hp)
  have := second_pre hf hi hM hM hh hc hb (hc.mem hp) hp hq hF hH hv
  rwa [diff_id hM (hc.mem hp), Mat.pull_one] at this

theorem MapAt.second_symm (hf : M.MapAt N 2 f p) (hM : M.Good 2) (hh : N.GoodMetric 1 h)
    (hp : p ∈ M.pts) (v) :
    (M.second N h f p v).Symm := /-impl-/ by
  have hc := hM.chart_isChart hp
  have hpc := hM.chart_dom hp
  obtain ⟨hb, hq, hH⟩ := hh.preferred_chart (hf.mem_pts hp)
  obtain ⟨F, hF⟩ := hf.exists_rep hM hh.good hc hb hpc hq
  rw [second_flex hf hh hc.toValid hb hpc hq hF hH]
  exact (StableAttractors.second_symm hF.reg (by rw [hF.coord_map hc.toValid hpc]; exact hH.metricAt) _).pull _

/-- Second form pulls back on precomposing the map. -/
theorem MapAt.second_precomp {a : ℕ} {L : Atlas a} {p : L} {u : L → M}
    (hf : M.MapAt N 2 f (u p)) (hu : L.MapAt M 2 u p)
    (hL : L.Good 2) (hM : M.Good 2) (hh : N.GoodMetric 1 h) (hp : p ∈ L.pts)
    (hv : ∀ w, (h (f (u p))).bil v ((M.diff N f (u p)).mv w) = 0) :
    L.second N h (f ∘ u) p v =
      (M.second N h f (u p) v).pull (L.diff M u p) := /-impl-/ by
  obtain ⟨c, hc, hpc⟩ := hM.exists_chart (hu.mem_pts hp)
  obtain ⟨hb, hq, hH⟩ := hh.preferred_chart (hf.mem_pts (hu.mem_pts hp))
  obtain ⟨F, hF⟩ := hf.exists_rep hM hh.good hc hb hpc hq
  rw [second_pre hf hu hL hM hh hc hb hp hpc hq hF hH hv,
    hf.second_chart hM hh hc hb hpc hq hF hH hv]

/-- Second form is invariant on postcomposing with an isometry. -/
theorem MetricIsoAt.second_postcomp {L : Atlas e} {r : L → Mat e} {u : N → L}
    (hu : N.MetricIsoAt L h r u (f p)) (hf : M.MapAt N 2 f p)
    (hM : M.Good 2) (hh : N.GoodMetric 1 h) (hr : L.GoodMetric 1 r)
    (hp : p ∈ M.pts) (v) :
    M.second L r (u ∘ f) p ((N.diff L u (f p)).mv v) =
      M.second N h f p v := /-impl-/ by
  have hc := hM.chart_isChart hp
  have hpc := hM.chart_dom hp
  obtain ⟨hb, hq, hH⟩ := hh.preferred_chart (hf.mem_pts hp)
  obtain ⟨F, hF⟩ := hf.exists_rep hM hh.good hc hb hpc hq
  rw [second_post hf hh hc.toValid hb hpc hq hF hH hu hr,
    second_flex hf hh hc.toValid hb hpc hq hF hH]

end Atlas

/-! ## Spacetime -/

namespace ST

variable {S T : ST} {p : S} {f : S → T} {c : Chart 4 S}
  {G : X 4 → Mat 4} {τ : X 4 → X 4}
  {x : X 4} {s : Set (X 4)}

variable {r : S → ℝ} {R : X 4 → ℝ}

theorem Regular.hess_chart (hs : S.Regular 1) (hc : S.IsChart 2 c) (hp : p ∈ c.dom)
    (hG : c.RepMetricAt 1 S.g (c.coord p) G)
    (hR : RepAt 2 (r ∘ c.pt) c.box (c.coord p) R) :
    S.hess r p = (StableAttractors.hess G R (c.coord p)).pull (c.jac p) := /-impl-/
  hs.goodMetric.hessian_chart hc hp hG hR

theorem Regular.box_chart (hs : S.Regular 1) (hc : S.IsChart 2 c) (hp : p ∈ c.dom)
    (hG : c.RepMetricAt 1 S.g (c.coord p) G)
    (hR : RepAt 2 (r ∘ c.pt) c.box (c.coord p) R) :
    S.box r p = StableAttractors.box G R (c.coord p) := /-impl-/ by
  rw [box, hs.hess_chart hc hp hG hR, ← hG.pull hc.toValid hp, Mat.trace_pull _ _ (hc.det _ hp)]
  rfl

theorem Regular.hess_coord (hs : (coord s G τ).Regular 1)
    (hx : x ∈ s) (hG : MetricAt 1 G x) (hR : CAt 2 R x) :
    (coord s G τ).hess R x = StableAttractors.hess G R x := /-impl-/ by
  simpa using hs.hess_chart (r := R) (hs.good.isChart Atlas.euclid_mem) hx
    (Chart.repMetricAt_euclid hG) (show RepAt _ _ _ _ R from ⟨EventuallyEq.refl .., hR⟩)

theorem Regular.box_coord (hs : (coord s G τ).Regular 1)
    (hx : x ∈ s) (hG : MetricAt 1 G x) (hR : CAt 2 R x) :
    (coord s G τ).box R x = StableAttractors.box G R x := /-impl-/ by
  rw [box, hs.hess_coord hx hG hR]
  rfl

theorem IsoAt.hess_pull (hf : S.IsoAt T f p) (hs : S.Regular 1) (ht : T.Regular 1) (hp : p ∈ S.pts)
    {r : T → ℝ} (hr : T.FuncAt 2 r (f p)) :
    S.hess (r ∘ f) p = (T.hess r (f p)).pull (S.diff T.toAtlas f p) := /-impl-/
  hf.metricIsoAt.hessian_pull hs.goodMetric ht.goodMetric hp hr

theorem IsoAt.box_pull (hf : S.IsoAt T f p) (hs : S.Regular 1) (ht : T.Regular 1) (hp : p ∈ S.pts)
    {r : T → ℝ} (hr : T.FuncAt 2 r (f p)) :
    S.box (r ∘ f) p = T.box r (f p) := /-impl-/ by
  rw [box, hf.hess_pull hs ht hp hr, ← hf.eq hp, Mat.trace_pull _ _ (hf.det hs hp)]
  rfl

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
