module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSurfaceDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEinstein
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Surface naturality and vacuum constraint equations

In preferred coordinates the map, metric and normal have the intended
values **at the point**, but one has to work a little to describe a field
nearby (the preferred frames used nearby need not even vary continuously).
We first prove the naturality results at a point by the chain rule, then
use the local-isometry result for the chart at that point to identify the
germs of the fundamental forms with the ones computed entirely in this
fixed chart (`Surface.model`). This proves the regularity assertions and
allows direct application of coordinate Gauss-Codazzi.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

section

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

namespace Surface

open Filter Lor
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

variable {l m : ℕ} {L : Mfd l} {M : Mfd m} {N P : Mfd 4}
    {g : Lor N} {U : Set N}
    {f : M → N} {x : M}

/-- Preferred coordinates of composite. -/
lemma comp {e : L → M} {x : L} (f : M → N) (he : ContinuousAt e x) :
    inCharts L N (f ∘ e) x (f (e x)) =ᶠ[𝓝 (L.chart x x)]
      inCharts M N f (e x) (f (e x)) ∘ inCharts L M e x (e x) := by
  have hm := (M.chart (e x)).open_source.eventually_mem (M.mem _)
  filter_upwards [((L.chart x).tendsto_symm (L.mem x)).eventually (he.eventually hm)]
    with y hy
  simp only [inCharts, Function.comp_apply, (M.chart _).left_inv hy]

lemma at_chart (e : L → M) (x : L) :
    inCharts L M e x (e x) (L.chart x x) = M.chart (e x) (e x) := by
  rw [inCharts, Function.comp_apply, Function.comp_apply, (L.chart x).left_inv (L.mem _)]

lemma jacmat_chart (e : L → M) (x : L) :
    jacmat (inCharts L M e x (e x)) (L.chart x x) = jac L M e x := rfl

lemma cd_chart {k : ℕ∞ω} {e : L → M} {x : L} (he : CdAt L M k e x) :
    ContDiffAt ℝ k (inCharts L M e x (e x)) (L.chart x x) :=
  he.contDiffAt (L.mem _) (M.mem _)

lemma first_congr {g' : Lor N} {f' : M → N}
    (hg : g.cone =ᶠ[𝓝 (f x)] g'.cone) (hf : f =ᶠ[𝓝 x] f') :
    g.first M f x = g'.first M f' x := by
  unfold first Mfd.pullback Lor.mat
  rw [jac_congr hf, hg.eq_of_nhds, hf.eq_of_nhds]

lemma normal_congr {M : Mfd 3} {f f' : M → N} {x : M} {g' : Lor N}
    (hg : g.cone =ᶠ[𝓝 (f x)] g'.cone) (hf : f =ᶠ[𝓝 x] f') :
    g.normal M f x = g'.normal M f' x := by
  rw [normal, normal, jac_congr hf, hg.eq_of_nhds, hf.eq_of_nhds]

lemma second_congr [SecondAPI] {g' : Lor N} {f' : M → N}
    (hg : g.cone =ᶠ[𝓝 (f x)] g'.cone) (hf : f =ᶠ[𝓝 x] f') :
    g.second M f x = g'.second M f' x := by
  unfold second
  rw [← hf.eq_of_nhds]
  apply Coord.second_congr
  · rw [at_chart]
    exact N.inChart_congr (hg.mono fun _ h => congrArg Cone.g h) (N.mem _)
  · exact (((M.chart x).tendsto_symm (M.mem _)).eventually hf).mono fun _ h =>
      congrArg (N.chart (f x)) h

lemma second_symm [SecondAPI] (hg : g.Regular 1 U) (hf : CdAt M N 2 f x)
    (hx : f x ∈ U) (ν : V 4) :
    (g.second M f x ν).IsSymm := by
  apply Coord.second_symm _ (cd_chart hf)
  rw [at_chart]
  exact (hg.isMetricAt hx).coord

lemma second_precomp [SecondAPI] {e : L → M} {x : L} {ν : V 4}
    (hg : g.Regular 1 U) (hf : CdAt M N 2 f (e x))
    (he : CdAt L M 2 e x) (hx : f (e x) ∈ U)
    (hn : (jac M N f (e x))ᵀ *ᵥ (g.mat (f (e x)) *ᵥ ν) = 0) :
    g.second L (f ∘ e) x ν = pull (g.second M f (e x) ν) (jac L M e x) := by
  have hmetric := (hg.isMetricAt hx).coord
  unfold second
  rw [Function.comp_apply, Coord.second_congr .rfl (comp f he.continuousAt),
      Coord.second_precomp _ _ (cd_chart he) _]
  · rw [at_chart, jacmat_chart]
  · rwa [at_chart, at_chart]
  · rw [at_chart]
    exact cd_chart hf
  · rwa [at_chart, jacmat_chart, at_chart, Mfd.inChart_center]

lemma normal_precomp {L M : Mfd 3} {e : L → M} {f : M → N} {x : L}
    (hg : (g.cone (f (e x))).Good) (hf : CdAt M N 1 f (e x)) (he : CdAt L M 1 e x)
    (hp : (g.first M f (e x)).PosDef) (hd : (jac L M e x).det ≠ 0) :
    g.normal L (f ∘ e) x = g.normal M f (e x) := by
  rw [normal, jac_comp x hf he]
  exact hg.normal_precomp hp hd

/-! ### Local isometry -/

section

variable {k : ℕ∞ω} {g' : Lor P} {W : Set P} {Φ : N → P}

lemma first_comp (hi : g.LocalIso g' k U W Φ) (hf : CdAt M N 1 f x) (hx : f x ∈ U) :
    g'.first M (Φ ∘ f) x = g.first M f x := by
  rw [first, Mfd.pullback_comp (hi.cdAt_one hx) hf, Mfd.pullback,
    (hi.eventuallyEq_mat hx).eq_of_nhds]
  rfl

lemma normal_comp {M : Mfd 3} {f : M → N} {x : M}
    (hi : g.LocalIso g' k U W Φ)
    (hg' : (g'.cone (Φ (f x))).Good) (hf : CdAt M N 1 f x)
    (hx : f x ∈ U) (hp : (g.first M f x).PosDef) :
    g'.normal M (Φ ∘ f) x = jac N P Φ (f x) *ᵥ g.normal M f x := by
  rw [normal, normal, Function.comp_apply, jac_comp x (hi.cdAt_one hx) hf, ← hi.cone _ hx]
  symm
  apply hg'.normal_pull (hi.det _ hx)
  change (pull (g'.mat _) _).PosDef
  rw [pull_mul, hi.mat hx]
  exact hp

lemma second_comp [SecondAPI]
    (hi : g.LocalIso g' 1 U W Φ) (hg' : g'.Regular 1 W)
    (hf : CdAt M N 2 f x) (hx : f x ∈ U) (ν : V 4) :
    g'.second M (Φ ∘ f) x (jac N P Φ (f x) *ᵥ ν) = g.second M f x ν := by
  unfold second
  have hj :
      jacmat (inCharts N P Φ (f x) (Φ (f x)))
          (inCharts M N f x (f x) (M.chart x x)) = jac N P Φ (f x) := by
    rw [at_chart, jacmat_chart]
  rw [Function.comp_apply, Coord.second_congr .rfl (comp Φ hf.continuousAt), ← hj]
  refine Coord.second_postcomp ?_ (cd_chart hf) ?_ ?_ ?_ ν
  · rw [at_chart, at_chart]
    exact (hg'.isMetricAt (hi.mapsTo hx)).coord
  · rw [at_chart]
    exact cd_chart (hi.cdAt hx)
  · rw [hj]
    exact hi.det _ hx
  · rw [at_chart]
    exact (N.inChart_congr (hi.eventuallyEq_mat hx).symm (N.mem _)).trans
      (Mfd.inChart_pullback (hi.cdAt_one hx) (N.mem _) (P.mem _) _)

lemma jac_eq_of_slice {M : Mfd 3} {k' : ℕ∞ω} {Ψ : N → P} {U' : Set N} {W' : Set P}
    (hi : g.LocalIso g' k U W Φ) (hi' : g.LocalIso g' k' U' W' Ψ)
    {f : M → N} {x : M} (hg' : (g'.cone (Φ (f x))).Good) (hf : CdAt M N 1 f x)
    (hx : f x ∈ U) (hx' : f x ∈ U') (hp : (g.first M f x).PosDef)
    (he : Φ ∘ f =ᶠ[𝓝 x] Ψ ∘ f) :
    jac N P Φ (f x) = jac N P Ψ (f x) := by
  have heq : Φ (f x) = Ψ (f x) := he.eq_of_nhds
  have hg : (g.cone (f x)).Good := by
    rw [← hi.cone _ hx]
    exact hg'.pull (hi.det _ hx)
  have hd : (prependCol (g.normal M f x) (jac M N f x)).det ≠ 0 :=
    (hg.normal_isUnitNormal hp).prependCol_det_ne
  refine mat_ext_mulVec fun v => ?_
  obtain ⟨r, w, rfl⟩ := prependCol_surjective hd v
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [← jac_comp x (hi.cdAt_one hx) hf, ← jac_comp x (hi'.cdAt_one hx') hf,
    jac_congr he, ← normal_comp hi hg' hf hx hp,
    ← normal_comp hi' (heq ▸ hg') hf hx' hp, normal_congr .rfl he]

end

lemma dataK_comp [SecondAPI] {M : Mfd 3} {g' : Lor P} {W : Set P}
    {Φ : N → P} (hi : g.LocalIso g' 1 U W Φ) (hg' : g'.Regular 1 W)
    {f : M → N} {x : M} (hf : CdAt M N 2 f x)
    (hx : f x ∈ U) (hp : (g.first M f x).PosDef) :
    g'.dataK M (Φ ∘ f) x = g.dataK M f x := by
  unfold dataK
  rw [normal_comp hi (hg'.good _ (hi.mapsTo hx)) (hf.of_le (by decide)) hx hp,
    second_comp hi hg' hf hx]

/-! ### From manifold to coordinates -/

lemma flat_first (g : Lor (flat 4)) (f : V m → V 4) :
    g.first (flat m) f = Coord.pullback f g.mat :=
  Mfd.pullback_flat ..

lemma flat_second (g : Lor (flat 4)) (f : V m → V 4) :
    g.second (flat m) f = Coord.second g.mat f := by
  funext x
  have h : (flat 4).inChart g.mat ((flat 4).chart (f x)) = g.mat :=
    congrArg Lor.mat (g.inChart_flat (f x))
  unfold second
  rw [h]
  rfl

lemma flat_dataK (g : Lor (flat 4)) (f : V 3 → V 4) (x : V 3) :
    g.dataK (flat 3) f x =
      Coord.second g.mat f x ((g.cone (f x)).normal (jacmat f x)) := by
  rw [dataK, normal, flat_second, jacmat_eq_jac]

section
open SmoothBranching.Extensions
variable {k : ℕ∞ω}

section
variable {f : V m → N} {x : V m}

lemma first_chart (g : Lor N) (hr : Reg N 2) (hf : CdAt (flat m) N 1 f x) :
    let e := N.chart (f x)
    g.first (flat m) f =ᶠ[𝓝 x] Coord.pullback (e ∘ f) (g.inChart e).mat := by
  intro e
  rw [← flat_first]
  have hi := (g.isoEmb_chart (k := 1) (hr.isChart (f x))).toLocalIso
  filter_upwards [hf.eventually reg_flat (hr.of_le (by decide)) (by decide),
    hf.continuousAt.eventually (e.open_source.eventually_mem (N.mem _))] with y hy h
  exact (first_comp hi hy h).symm

lemma contDiffAt_first (hg : g.Regular k U)
    (hf : CdAt (flat m) N (k + 1) f x) (hx : f x ∈ U) :
    ContDiffAt ℝ k (g.first (flat m) f) x := by
  let e := N.chart (f x)
  have hF : ContDiffAt ℝ (k + 1) (e ∘ f) x := cd_chart hf
  have hG : ContDiffAt ℝ k (g.inChart e).mat (e (f x)) := hg.smooth _ hx _ (N.mem _)
  exact (Coord.contDiffAt_pullback hG hF).congr_of_eventuallyEq
    (first_chart g hg.reg₂ (hf.of_le le_add_self))

end

/-- Coordinate model of the hypersurface and its unit normal. -/
structure Model (k : ℕ∞ω) (g : Lor N) (f : V 3 → N) (x : V 3)
    (G : V 4 → Mat 4 4) (F ν : V 3 → V 4) : Prop where
  metric : Coord.IsMetricAt (k + 1) G (F x)
  cd : ContDiffAt ℝ (k + 1 + 1) F x
  cd_normal : ContDiffAt ℝ k ν x
  normal : ∀ᶠ y in 𝓝 x, IsUnitNormal (G (F y)) (jacmat F y) (ν y)
  first : g.first (flat 3) f =ᶠ[𝓝 x] Coord.pullback F G
  second : g.dataK (flat 3) f =ᶠ[𝓝 x] fun y => Coord.second G F y (ν y)

variable [SecondAPI] {f : V 3 → N} {x : V 3}

lemma model (hg : g.Regular (k + 1) U) (hf : CdAt (flat 3) N (k + 1 + 1) f x)
    (hx : f x ∈ U) (hp : (g.first (flat 3) f x).PosDef) :
    let e := N.chart (f x)
    ∃ ν, Model k g f x (g.inChart e).mat (e ∘ f) ν := by
  intro e
  let a := g.inChart e
  let F := e ∘ f
  have ha : Coord.IsMetricAt (k + 1) a.mat (F x) := (hg.isMetricAt hx).coord
  have hF : ContDiffAt ℝ (k + 1 + 1) F x := cd_chart hf
  have hd := hf.of_le (show (2 : ℕ∞ω) ≤ _ by rw [add_assoc]; exact le_add_self)
  have he : IsChart N (1 + 1) e := hg.reg₂.isChart _
  -- The chart map is a local isometry.
  let S := e.source ∩ U
  let W := e.target ∩ e.symm ⁻¹' U
  have hi : g.LocalIso a 1 S W e :=
    (g.isoEmb_chart he).toLocalIso.mono (e.open_source.inter hg.isOpen)
      Set.inter_subset_left fun _ h =>
        ⟨e.map_source h.1, show _ ∈ U by rw [e.left_inv h.1]; exact h.2⟩
  have hw : a.Regular 1 W := (hg.of_le le_add_self).inChartOn he
  have hxS : f x ∈ S := ⟨N.mem _, hx⟩
  have hxW : F x ∈ W := hi.mapsTo hxS
  have hh : g.first (flat 3) f =ᶠ[𝓝 x] Coord.pullback F a.mat :=
    first_chart g hg.reg₂ (hd.of_le (by decide))
  -- Positivity persists in the fixed chart.
  have hpos : (Coord.pullback F a.mat x).PosDef := hh.eq_of_nhds ▸ hp
  have hpos' := (Coord.contDiffAt_pullback ha.contDiffAt hF).continuousAt.tendsto.eventually_posDef
    hpos ((hF.continuousAt.eventually ha.eventually_isSymm).mono fun _ h => h.pull _)
  let ν := fun y => (a.cone (F y)).normal (jacmat F y)
  refine ⟨ν, ha, hF, ?_, ?_, hh, ?_⟩
  · have hc := (goodOn_flat.mp hw.toGoodOn).2.continuousAt (hw.isOpen.mem_nhds hxW)
    exact Cone.contDiffAt_normal (hc.comp hF.continuousAt)
      ((ha.contDiffAt.comp x (hF.of_le le_self_add)).of_le le_self_add)
      (hF.jacmat le_self_add) (hw.good _ hxW) hpos
  · filter_upwards [hF.continuousAt.eventually (hw.isOpen.eventually_mem hxW), hpos']
      with y hy hp
    exact (hw.good _ hy).normal_isUnitNormal hp
  · filter_upwards [hd.continuousAt.eventually (hi.isOpen.eventually_mem hxS),
      hd.eventually reg_flat hg.reg₂ (by decide), hpos', hh] with y hy hd hp heq
    have hp' : (g.first (flat 3) f y).PosDef := by rwa [heq]
    exact (dataK_comp hi hw hd hy hp').symm.trans (flat_dataK a F y)

lemma contDiffAt_dataK (hg : g.Regular (k + 1) U)
    (hf : CdAt (flat 3) N (k + 1 + 1) f x) (hx : f x ∈ U)
    (hp : (g.first (flat 3) f x).PosDef) :
    ContDiffAt ℝ k (g.dataK (flat 3) f) x := by
  obtain ⟨ν, s⟩ := model hg hf hx hp
  exact (Coord.contDiffAt_second s.metric s.cd s.cd_normal).congr_of_eventuallyEq s.second

end

end Surface

open scoped Matrix.Norms.Elementwise

/-- Vacuum constraints, allowing a cosmological constant. -/
public lemma Lor.Regular.constraintsΛ [SecondAPI]
    {N : Mfd 4} {g : Lor N} {U : Set N} {f : V 3 → N} {x : V 3} {Λ : ℝ}
    (hg : g.Regular 2 U) (hf : CdAt (flat 3) N 3 f x) (hx : f x ∈ U)
    (hp : (g.first (flat 3) f x).PosDef) (hR : N.ricci g.mat (f x) = Λ • g.mat (f x)) :
    Coord.ham (g.first (flat 3) f) (g.dataK (flat 3) f) x = 2 * Λ ∧
    Coord.mom (g.first (flat 3) f) (g.dataK (flat 3) f) x = 0 := by
  let e := N.chart (f x)
  let G := (g.inChart e).mat
  let F := e ∘ f
  obtain ⟨ν, s⟩ : ∃ ν, Surface.Model 1 g f x G F ν := Surface.model hg hf hx hp
  have hs : Coord.SpacelikeAt G F ν (g.first (flat 3) f) (g.dataK (flat 3) f) x :=
    ⟨s.metric, s.cd, s.cd_normal,
      s.normal.mono fun _ t => t.unit,
      s.normal.mono fun _ t => t.perp_zero,
      s.first, s.second, hp⟩
  have hRic : Coord.ricci G (F x) = Λ • G (F x) := by
    have h : G (F x) = g.mat (f x) := g.inChart_chart_mat _
    rw [h]
    exact hR
  have hEin := eq_neg_of_add_eq_zero_left ((s.metric.einstein_add_smul_eq_zero Λ).mpr hRic)
  have hn := s.normal.self_of_nhds
  obtain ⟨h1, h2⟩ := Coord.gc hs
  constructor
  · rw [h1, hEin, neg_bil, smul_bil, hn.unit, mul_neg_one, neg_neg]
  · funext i
    rw [h2, hEin, neg_bil, smul_bil]
    change -(Λ * bil _ _ ((jacmat F x).col i)) = 0
    rw [hn.perp_col, mul_zero, neg_zero]

/-! ### Assembly -/

open Lor

public theorem makeSurfaceAPI [SecondAPI] : SurfaceAPI where
  first_congr := Surface.first_congr
  normal_congr := Surface.normal_congr
  second_congr := Surface.second_congr
  dataK_congr hg hf := by
    rw [dataK, dataK, Surface.second_congr hg hf, Surface.normal_congr hg hf]
  second_symm := Surface.second_symm
  reverse_normal hg hp := hg.normal_reverse hp
  reverse_dataK {M N g f x} hg hp := by
    unfold dataK second
    have hn : g.reverse.normal M f x = -g.normal M f x := hg.normal_reverse hp
    rw [hn, show g.reverse.mat = g.mat from rfl]
    ext i j
    simp only [Coord.second, Matrix.neg_apply, Matrix.of_apply, bil_neg_left]

  first_precomp g _ _ _ hf he := Mfd.pullback_comp hf he _
  second_precomp := Surface.second_precomp
  normal_precomp := Surface.normal_precomp
  dataK_precomp hg hf he hx hp hd := by
    have h := hg.good _ hx
    unfold dataK
    rw [Surface.normal_precomp h (hf.of_le (by decide)) (he.of_le (by decide)) hp hd,
      Surface.second_precomp hg hf he hx]
    exact (h.normal_isUnitNormal hp).perp_zero

  first_comp hi _ _ hf hx := Surface.first_comp hi hf hx
  second_comp hi hg' _ _ hf hx := Surface.second_comp hi hg' hf hx
  normal_comp hi _ _ hg' hf hx := Surface.normal_comp hi hg' hf hx
  dataK_comp := Surface.dataK_comp
  jac_eq_of_slice := Surface.jac_eq_of_slice

  contDiffAt_first := Surface.contDiffAt_first
  contDiffAt_dataK := Surface.contDiffAt_dataK
  flat_first := Surface.flat_first
  flat_second := Surface.flat_second
  ofSlice_normal_tx g t x h := by
    rw [normal, ← jacmat_eq_jac, jacmat_tx_eq_sliceIncl]
    exact h.normal_sliceIncl
  constraints hg hf hx hp hR := by
    simpa only [mul_zero] using
      hg.constraintsΛ (Λ := 0) hf hx hp (by rwa [zero_smul])

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.makeSurfaceAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
