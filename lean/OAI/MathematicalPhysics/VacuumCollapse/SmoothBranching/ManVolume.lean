module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables for volume measures on manifolds

We work with a given measure, positive continuous density w.r.t. coordinates.
`IsVol` is local: in each preferred chart. We give global change of variables
theorems on any pair of manifolds of equal dimension, for injective maps
differentiable (even just within a measurable set). The Jacobian density
equation is given in preferred tangent coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal

variable {n : ℕ}

lemma matCL_det (A : Mat n n) : (matCL n n A).det = A.det :=
  LinearMap.det_toLin' A

def chartDens (M : Mfd n) (ρ : M → ℝ) (p : M) (x : V n) : ℝ :=
  ρ ((M.chart p).symm x) * |(jac (flat n) M (M.chart p).symm x).det|

structure IsVol (M : Mfd n) [MeasurableSpace M] (ρ : M → ℝ) (μ : Measure M) : Prop where
  pos (x : M) : 0 < ρ x
  continuous (p : M) : ContinuousOn (chartDens M ρ p) (M.chart p).target
  chart (p : M) {s : Set (V n)} (hs : MeasurableSet s) (h : s ⊆ (M.chart p).target) (g : M → ℝ≥0∞) :
    ∫⁻ y in (M.chart p).symm '' s, g y ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (chartDens M ρ p x) * g ((M.chart p).symm x)

namespace IsVol

private lemma local_image {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} {s : Set X}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) (hi : InjOn f s) {μ : Measure X} {ν : Measure Y}
    {g : X → ℝ≥0∞} {h : Y → ℝ≥0∞} (U : X → Set X) (hU : ∀ x ∈ s, U x ∈ 𝓝[s] x)
    (hl : ∀ x t, MeasurableSet t → t ⊆ s → t ⊆ U x →
      ∫⁻ y in f '' t, h y ∂ν = ∫⁻ z in t, g z ∂μ) :
    ∫⁻ y in f '' s, h y ∂ν = ∫⁻ z in s, g z ∂μ := by
  choose! V ho hx hsU using fun x h => mem_nhdsWithin.mp (hU x h)
  obtain ⟨t, ht, hc, hcov⟩ := countable_cover_nhdsWithin (s := s) (f := V)
    fun x h => mem_nhdsWithin_of_mem_nhds ((ho x h).mem_nhds (hx x h))
  rcases t.eq_empty_or_nonempty with rfl|hne
  · simp only [biUnion_empty, subset_empty_iff] at hcov
    simp [hcov]
  obtain ⟨p, rfl⟩ := hc.exists_eq_range hne
  let w := disjointed fun i => V (p i) ∩ s
  have wm : ∀ i, MeasurableSet (w i) := MeasurableSet.disjointed
    fun i => (ho _ (ht (mem_range_self i))).measurableSet.inter hs
  have ws (i) : w i ⊆ s := (disjointed_subset _ i).trans inter_subset_right
  have wu (i) : w i ⊆ U (p i) :=
    (disjointed_subset _ i).trans (hsU _ (ht (mem_range_self i)))
  have wc : ⋃ i, w i = s := by
    rw [iUnion_disjointed, ← iUnion_inter]
    rw [biUnion_range] at hcov
    exact inter_eq_self_of_subset_right hcov
  have wd : Pairwise (Function.onFun Disjoint w) := disjoint_disjointed _
  have wd' : Pairwise (Function.onFun Disjoint fun i => f '' w i) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx',rfl⟩ ⟨y,hy',he⟩
    exact disjoint_left.mp (wd hij) hx' (hi (ws _ hy') (ws _ hx') he ▸ hy')
  rw [← wc, image_iUnion, lintegral_iUnion wm wd, lintegral_iUnion _ wd']
  · exact tsum_congr fun i => hl _ _ (wm _) (ws _) (wu i)
  · exact fun i => (wm i).image_of_continuousOn_injOn (hf.mono (ws i)) (hi.mono (ws i))

variable {M N : Mfd n} [MeasurableSpace M] [MeasurableSpace N]
  {ρ : M → ℝ} {σ : N → ℝ} {μ : Measure M} {ν : Measure N}

lemma chartDens_pos (hM : IsVol M ρ μ) (p : M) {x : V n} (hx : x ∈ (M.chart p).target) :
    0 < chartDens M ρ p x := by
  refine mul_pos (hM.pos _) (abs_pos.mpr ?_)
  have hy := (M.chart p).map_target hx
  have h := congrArg Matrix.det ((M.isChart p).jac_left_inv hy)
  rw [(M.chart p).right_inv hx, Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul (ne_zero_of_eq_one h)

variable [BorelSpace M] [BorelSpace N]

lemma lintegral_param (hN : IsVol N σ ν)
    {s : Set (V n)} (hs : MeasurableSet s) {f : V n → N} {D : V n → Mat n n}
    (hf : ∀ x ∈ s, HasJacWithinAt (flat n) N f (D x) s x)
    (hi : InjOn f s) (g : N → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂ν =
      ∫⁻ x in s, ENNReal.ofReal (σ (f x) * |(D x).det|) * g (f x) := by
  refine local_image hs (fun x hx => (hf x hx).1) hi
    (fun x => f ⁻¹' (N.chart (f x)).source)
    (fun x hx => (hf x hx).1 ((N.chart _).open_source.mem_nhds (N.mem _))) ?_
  intro x t ht hts he
  let e := N.chart (f x)
  have map : MapsTo f t e.source := he
  let D' (x) := jac N (flat n) e (f x) * D x
  have hD (x) (hx : x ∈ t) : HasFDerivWithinAt (e ∘ f) (matCL n n (D' x)) t x :=
    hasJacWithinAt_flat_iff.mp
      ((((N.isChart _).cdAt (map hx)).hasJacAt le_rfl).comp_hasJacWithinAt _
        ((hf _ (hts hx)).mono hts))
  have hj : InjOn (e ∘ f) t := e.injOn.comp (hi.mono hts) map
  have hm := ht.image_of_continuousOn_injOn
    (fun x hx => (hD x hx).continuousWithinAt) hj
  have heq : e.symm '' ((e ∘ f) '' t) = f '' t := by
    rw [← image_comp]
    exact image_congr fun y hy => e.left_inv (map hy)
  rw [← heq, hN.chart _ hm (image_subset_iff.mpr fun y hy => e.map_source (map hy)),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hD hj]
  refine setLIntegral_congr_fun ht fun y hy => ?_
  rw [matCL_det, Function.comp_apply, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |(D' y).det|, chartDens,
    e.left_inv (map hy), mul_assoc (σ _), ← abs_mul, ← Matrix.det_mul]
  unfold D'
  rw [← Matrix.mul_assoc, (N.isChart _).jac_left_inv (map hy), Matrix.one_mul]

variable [PolishSpace M]

lemma lintegral_image (hM : IsVol M ρ μ) (hN : IsVol N σ ν)
    {s : Set M} (hs : MeasurableSet s) {f : M → N} {D : M → Mat n n}
    (hf : ∀ x ∈ s, HasJacWithinAt M N f (D x) s x)
    (hi : InjOn f s) {d : M → ℝ}
    (hd : ∀ x ∈ s, σ (f x) * |(D x).det| = ρ x * d x) (g : N → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂ν = ∫⁻ x in s, ENNReal.ofReal (d x) * g (f x) ∂μ := by
  refine local_image hs (fun x hx => (hf x hx).1) hi (fun x => (M.chart x).source)
    (fun x _ => mem_nhdsWithin_of_mem_nhds ((M.chart x).open_source.mem_nhds (M.mem _))) ?_
  intro p t ht hts he
  let e := M.chart p
  have het : e '' t ⊆ e.target := image_subset_iff.mpr fun x hx => e.map_source (he hx)
  have eqt : e.symm '' (e '' t) = t := by
    rw [← image_comp]
    exact (image_congr fun x hx => e.left_inv (he hx)).trans (image_id t)
  have map : MapsTo e.symm (e '' t) s :=
    image_subset_iff.mp (eqt.trans_subset hts)
  have hj : InjOn (f ∘ e.symm) (e '' t) := hi.comp (e.symm.injOn.mono het) map
  have hm := ht.image_of_continuousOn_injOn (e.continuousOn.mono he) (e.injOn.mono he)
  have hD (x) (hx : x ∈ e '' t) :
      HasJacWithinAt (flat n) N (f ∘ e.symm)
        (D (e.symm x) * jac (flat n) M e.symm x) (e '' t) x :=
    (hf _ (map hx)).comp _
      (((M.isChart p).symm_cdAt (het hx)).hasJacAt le_rfl).hasJacWithinAt map
  rw [← eqt, ← image_comp, hN.lintegral_param hm hD hj, hM.chart p hm het]
  refine setLIntegral_congr_fun hm fun x hx => ?_
  rw [Matrix.det_mul, abs_mul, Function.comp_apply,
    ← mul_assoc (σ _), hd _ (map hx), mul_right_comm (ρ _), ← chartDens,
    ENNReal.ofReal_mul (hM.chartDens_pos p (het hx)).le, mul_assoc]

end IsVol

section

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]

/-- A one-to-one change of variables from part of `μ` onto `ν`. Includes continuity on `s`. -/
structure Change (μ : Measure X) (s : Set X) (f : X → Y) (d : X → ℝ) (ν : Measure Y) : Prop where
  ms : MeasurableSet s
  cont : ContinuousOn f s
  inj : InjOn f s
  nn : ∀ x ∈ s, 0 ≤ d x
  density : ContinuousOn d s
  push : ∀ g : Y → ℝ≥0∞, Measurable g →
    ∫⁻ y, g y ∂ν = ∫⁻ x in s, ENNReal.ofReal (d x) * g (f x) ∂μ

namespace Change

variable {μ : Measure X} {s : Set X} {f : X → Y} {d : X → ℝ} {ν : Measure Y}

lemma congr (h : Change μ s f d ν) {f' : X → Y} {d' : X → ℝ}
    (hf : EqOn f' f s) (hd : EqOn d' d s) :
    Change μ s f' d' ν := by
  refine ⟨h.ms, h.cont.congr hf, ?_, fun x hx => hd hx ▸ h.nn x hx, h.density.congr hd, ?_⟩
  · exact fun x hx y hy he => h.inj hx hy ((hf hx).symm.trans (he.trans (hf hy)))
  · intro g hg
    rw [h.push g hg]
    exact setLIntegral_congr_fun h.ms fun x hx => by rw [hf hx, hd hx]

variable [BorelSpace X] [BorelSpace Y] [PolishSpace X] [PolishSpace Y]

lemma me (h : Change μ s f d ν) : MeasurableEmbedding (s.domRestrict f) :=
  h.cont.measurableEmbedding h.ms h.inj

lemma map (h : Change μ s f d ν) :
    Measure.map (s.domRestrict f)
      ((μ.comap Subtype.val).withDensity fun x => ENNReal.ofReal (d x)) = ν := by
  have hd : Measurable (fun x : s => ENNReal.ofReal (d x)) :=
    h.density.domRestrict.measurable.ennreal_ofReal
  ext t ht
  rw [← lintegral_indicator_one ht, h.me.lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_indicator_one ht, h.push (t.indicator 1) (measurable_const.indicator ht),
    ← lintegral_subtype_comap h.ms]
  rfl

lemma lintegral (h : Change μ s f d ν) (g : Y → ℝ≥0∞) :
    ∫⁻ y, g y ∂ν = ∫⁻ x in s, ENNReal.ofReal (d x) * g (f x) ∂μ := by
  have hd : Measurable (fun x : s => ENNReal.ofReal (d x)) :=
    h.density.domRestrict.measurable.ennreal_ofReal
  rw [← h.map, h.me.lintegral_map, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← lintegral_subtype_comap h.ms]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral (h : Change μ s f d ν) (g : Y → E) :
    ∫ y, g y ∂ν = ∫ x in s, d x • g (f x) ∂μ := by
  rw [← h.map, h.me.integral_map, ← integral_subtype_comap h.ms]
  have hd : Measurable (fun x : s => (d x).toNNReal) := h.density.domRestrict.measurable.real_toNNReal
  rw [show (fun x : s => ENNReal.ofReal (d x)) = (fun x : s => ((d x).toNNReal : ℝ≥0∞)) from rfl,
    integral_withDensity_eq_integral_smul₀ hd.aemeasurable]
  congr 1
  ext x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (h.nn x x.2)]
  rfl

lemma integrable (h : Change μ s f d ν) (g : Y → E) :
    Integrable g ν ↔ IntegrableOn (fun x => d x • g (f x)) s μ := by
  rw [← h.map, h.me.integrable_map_iff, integrableOn_iff_comap_subtypeVal h.ms]
  have hd : Measurable (fun x : s => (d x).toNNReal) := h.density.domRestrict.measurable.real_toNNReal
  rw [show (fun x : s => ENNReal.ofReal (d x)) = (fun x : s => ((d x).toNNReal : ℝ≥0∞)) from rfl,
    integrable_withDensity_iff_integrable_smul₀ hd.aemeasurable]
  apply iff_of_eq
  congr 1
  ext x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (h.nn x x.2)]
  rfl

lemma cut (h : Change μ s f d ν) {t : Set Y} (ht : MeasurableSet t) :
    Change μ (s ∩ f ⁻¹' t) f d (ν.restrict t) := by
  have hs : MeasurableSet (s ∩ f ⁻¹' t) := by
    have hm := (MeasurableEmbedding.subtype_coe h.ms).measurableSet_image'
      (h.me.measurable ht)
    change MeasurableSet (Subtype.val '' (Subtype.val ⁻¹' (f ⁻¹' t) : Set s)) at hm
    simpa only [image_preimage_eq_inter_range, Subtype.range_coe, inter_comm]
      using hm
  refine ⟨hs, h.cont.mono inter_subset_left, h.inj.mono inter_subset_left,
    fun _ hx => h.nn _ hx.1, h.density.mono inter_subset_left, ?_⟩
  intro g _
  rw [← lintegral_indicator ht, h.lintegral,
    ← inter_eq_self_of_subset_left (show s ∩ f ⁻¹' t ⊆ s from inter_subset_left),
    ← Measure.restrict_restrict hs, ← lintegral_indicator hs]
  refine setLIntegral_congr_fun h.ms fun x hx => ?_
  by_cases hy : f x ∈ t <;> simp [hx, hy]

lemma subset (h : Change μ s f d ν) {u : Set X} (hu : MeasurableSet u) (hus : u ⊆ s) :
    Change μ u f d (ν.restrict (f '' u)) := by
  convert h.cut (hu.image_of_continuousOn_injOn (h.cont.mono hus) (h.inj.mono hus)) using 1
  ext x
  exact ⟨fun hx => ⟨hus hx, mem_image_of_mem _ hx⟩, fun ⟨hx,_,hy,e⟩ => h.inj (hus hy) hx e ▸ hy⟩

variable [PolishSpace Z] [PolishSpace W] [BorelSpace Z] [BorelSpace W]

lemma comp {t : Set Y} {g : Y → Z} {e : Y → ℝ} {κ : Measure Z}
    (k : Change ν t g e κ) (h : Change μ s f d (ν.restrict t)) (m : MapsTo f s t) :
    Change μ s (g ∘ f) (fun x => d x * e (f x)) κ := by
  refine ⟨h.ms, k.cont.comp h.cont m, k.inj.comp h.inj m,
    fun x hx => mul_nonneg (h.nn x hx) (k.nn _ (m hx)),
    h.density.mul (k.density.comp h.cont m), ?_⟩
  intro a _
  rw [k.lintegral, h.lintegral]
  exact setLIntegral_congr_fun h.ms fun x hx => by
    rw [ENNReal.ofReal_mul (h.nn x hx), mul_assoc]; rfl

lemma comp_cut {t : Set Y} {g : Y → Z} {e : Y → ℝ} {κ : Measure Z}
    (k : Change ν t g e κ) (h : Change μ s f d ν) :
    Change μ (s ∩ f ⁻¹' t) (g ∘ f) (fun x => d x * e (f x)) κ :=
  k.comp (h.cut k.ms) fun _ hx => hx.2

lemma prod {κ : Measure Z} {ρ : Measure W}
    [SFinite μ] [SFinite κ] [SFinite ρ]
    {t : Set Z} {g : Z → W} {e : Z → ℝ}
    (h : Change μ s f d ν) (k : Change κ t g e ρ) :
    Change (μ.prod κ) (s ×ˢ t) (Prod.map f g) (fun x => d x.1 * e x.2) (ν.prod ρ) := by
  have hc : ContinuousOn (Prod.map f g) (s ×ˢ t) :=
    (h.cont.comp continuous_fst.continuousOn fun _ hx => hx.1).prodMk
      (k.cont.comp continuous_snd.continuousOn fun _ hx => hx.2)
  have hd : ContinuousOn (fun x => d x.1 * e x.2) (s ×ˢ t) :=
    (h.density.comp continuous_fst.continuousOn fun _ hx => hx.1).mul
      (k.density.comp continuous_snd.continuousOn fun _ hx => hx.2)
  have hm := h.ms.prod k.ms
  refine ⟨hm, hc, h.inj.prodMap k.inj,
    fun x hx => mul_nonneg (h.nn _ hx.1) (k.nn _ hx.2), hd, ?_⟩
  intro a ha
  rw [lintegral_prod _ ha.aemeasurable, setLIntegral_prod, h.lintegral]
  · refine setLIntegral_congr_fun h.ms fun x hx => ?_
    rw [k.lintegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun k.ms fun y _ => by
      rw [ENNReal.ofReal_mul (h.nn x hx), mul_assoc]; rfl
  · exact (hd.aemeasurable hm).ennreal_ofReal.mul (ha.comp_aemeasurable (hc.aemeasurable hm))

omit [BorelSpace X] [BorelSpace Y] [PolishSpace X] [PolishSpace Y] in
lemma ofMP (mp : MeasurePreserving f (μ.restrict s) ν) (ms : MeasurableSet s)
    (c : ContinuousOn f s) (i : InjOn f s) :
    Change μ s f (fun _ => 1) ν := by
  refine ⟨ms, c, i, fun _ _ => zero_le_one, continuousOn_const, ?_⟩
  intro g hg
  simpa only [ENNReal.ofReal_one, one_mul] using (mp.lintegral_comp hg).symm

omit [BorelSpace X] [BorelSpace Y] [PolishSpace X] [PolishSpace Y] in
lemma mp (h : Change μ s f d ν) (mf : Measurable f) (md : Measurable d) :
    MeasurePreserving f ((μ.restrict s).withDensity fun x => ENNReal.ofReal (d x)) ν := by
  refine ⟨mf, ?_⟩
  ext t ht
  have hg : Measurable (t.indicator (1 : Y → ℝ≥0∞)) := measurable_const.indicator ht
  rw [← lintegral_indicator_one ht, lintegral_map hg mf,
    lintegral_withDensity_eq_lintegral_mul _ md.ennreal_ofReal _,
    ← lintegral_indicator_one ht, h.push _ hg]
  · rfl
  · exact hg.comp mf

end Change
end

namespace IsVol

variable {M N : Mfd n} [MeasurableSpace M] [MeasurableSpace N]
  {ρ : M → ℝ} {σ : N → ℝ} {μ : Measure M} {ν : Measure N}

lemma change_chart (hM : IsVol M ρ μ) (p : M) :
    Change volume (M.chart p).target (M.chart p).symm (chartDens M ρ p)
      (μ.restrict (M.chart p).source) := by
  let e := M.chart p
  have ms := e.open_target.measurableSet
  refine ⟨ms, e.symm.continuousOn, e.symm.injOn, fun _ hx => (hM.chartDens_pos p hx).le,
    hM.continuous p, ?_⟩
  intro g _
  rw [← hM.chart p ms Subset.rfl, e.symm_image_target_eq_source]

variable [BorelSpace M] [PolishSpace M]

lemma of_chart (pos : ∀ x, 0 < ρ x)
    (h : ∀ p : M, Change volume (M.chart p).target (M.chart p).symm (chartDens M ρ p)
      (μ.restrict (M.chart p).source)) :
    IsVol M ρ μ := by
  refine ⟨pos, fun p => (h p).density, ?_⟩
  intro p s hs hss g
  have hm := hs.image_of_continuousOn_injOn
    ((h p).cont.mono hss) ((h p).inj.mono hss)
  have H := ((h p).subset hs hss).lintegral g
  rwa [Measure.restrict_restrict hm, inter_eq_self_of_subset_left
    (image_subset_iff.mpr fun x hx => (M.chart p).map_target (hss hx))] at H

lemma change [BorelSpace N]
    (hM : IsVol M ρ μ) (hN : IsVol N σ ν)
    {s : Set M} (hs : MeasurableSet s) {f : M → N} {D : M → Mat n n}
    (hf : ∀ x ∈ s, HasJacWithinAt M N f (D x) s x)
    (hi : InjOn f s) {d : M → ℝ} (cd : ContinuousOn d s)
    (hd : ∀ x ∈ s, σ (f x) * |(D x).det| = ρ x * d x) :
    Change μ s f d (ν.restrict (f '' s)) := by
  refine ⟨hs, fun x hx => (hf x hx).1, hi, ?_, cd,
    fun g _ => hM.lintegral_image hN hs hf hi hd g⟩
  intro x hx
  apply nonneg_of_mul_nonneg_right _ (hM.pos x)
  rw [← hd x hx]
  exact mul_nonneg (hN.pos _).le (abs_nonneg _)

end IsVol

private lemma isVol_unif {M : Mfd n} [MeasurableSpace M] [BorelSpace M] [PolishSpace M]
    {μ : Measure M}
    (same : ∀ p q : M, M.chart p = M.chart q)
    (full : ∀ p : M, (M.chart p).target = univ)
    (h : ∀ p : M, MeasurePreserving (M.chart p).symm volume μ) :
    IsVol M (fun _ => 1) μ := by
  refine IsVol.of_chart (fun _ => one_pos) fun p => ?_
  have src : (M.chart p).source = univ := eq_univ_of_forall fun x => by
    rw [same p x]
    exact M.mem x
  have dens : chartDens M (fun _ => 1) p = fun _ => 1 := by
    ext x
    let y := (M.chart p).symm x
    have he := jac_chart_symm (M := M) (x := y)
    rw [same y p, (M.chart p).right_inv (by rw [full]; trivial)] at he
    rw [chartDens, he, Matrix.det_one, abs_one, one_mul]
  rw [src, Measure.restrict_univ, dens]
  exact .ofMP (by rw [full, Measure.restrict_univ]; exact h p)
    (M.chart p).open_target.measurableSet (M.chart p).symm.continuousOn (M.chart p).symm.injOn

lemma isVol_flat : IsVol (flat n) (fun _ => 1) volume :=
  isVol_unif (fun _ _ => rfl) (fun _ => rfl) fun _ => MeasurePreserving.id _

lemma isVol_line : IsVol line (fun _ => 1) volume :=
  isVol_unif (fun _ _ => rfl) (fun _ => rfl) fun _ => volume_preserving_piUnique _

section Product

variable {m : ℕ}
open Matrix

lemma vprod_dot (x y : V m × V n) :
    vprod m n x ⬝ᵥ vprod m n y = x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2 := by
  rw [dotProduct, Fin.sum_univ_add]
  simp only [vprod_castAdd, vprod_natAdd, dotProduct]

lemma vprod_single_fst (i : Fin m) (r : ℝ) :
    vprod m n (Pi.single i r, 0) = Pi.single (i.castAdd n) r := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro k
    rw [vprod_castAdd]
    simp [Pi.single_apply]
  · intro k
    rw [vprod_natAdd, Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    rfl

lemma vprod_single_snd (i : Fin n) (r : ℝ) :
    vprod m n (0, Pi.single i r) = Pi.single (i.natAdd m) r := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro k
    rw [vprod_castAdd, Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    rfl
  · intro k
    rw [vprod_natAdd]
    simp [Pi.single_apply]

lemma det_of_vprod_dot (A : Mat (m+n) (m+n)) (B : Mat m m) (C : Mat n n)
    (h : ∀ x y, vprod m n x ⬝ᵥ A *ᵥ vprod m n y = x.1 ⬝ᵥ B *ᵥ y.1 + x.2 ⬝ᵥ C *ᵥ y.2) :
    A.det = B.det * C.det := by
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  rw [← det_submatrix_equiv_self e, ← det_fromBlocks_zero₂₁ B 0 C]
  congr 1
  let unit : Fin m ⊕ Fin n → V m × V n :=
    Sum.elim (fun i => (Pi.single i 1, 0)) (fun i => (0, Pi.single i 1))
  have hu (i) : vprod m n (unit i) = Pi.single (e i) 1 := by
    cases i <;> simp [unit, e, vprod_single_fst, vprod_single_snd]
  ext i j
  specialize h (unit i) (unit j)
  rw [hu, hu, mulVec_single_one, single_dotProduct, one_mul, col_apply] at h
  rw [submatrix_apply, h]
  cases i <;> cases j <;> simp [unit, single_dotProduct]

lemma det_of_vprod_mulVec (A : Mat (m+n) (m+n)) (B : Mat m m) (C : Mat n n)
    (h : ∀ y, A *ᵥ vprod m n y = vprod m n (B *ᵥ y.1, C *ᵥ y.2)) :
    A.det = B.det * C.det :=
  det_of_vprod_dot A B C fun x y => by rw [h, vprod_dot]

lemma mp_vprod : MeasurePreserving (vprod m n) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ => ℝ))

lemma mp_vprod_symm : MeasurePreserving (vprod m n).symm volume volume :=
  MeasurePreserving.symm (vprod m n).toHomeomorph.toMeasurableEquiv mp_vprod

lemma hasJacAt_vprod_fst (x : V (m+n)) :
    HasJacAt (flat (m+n)) (flat m) (fun x => ((vprod m n).symm x).1) (fstMat m n) x := by
  rw [hasJacAt_flat_iff, show (fun x => ((vprod m n).symm x).1) =
    ⇑(matCL _ _ (fstMat m n)) from funext fun x => (fstMat_mulVec x).symm]
  exact ContinuousLinearMap.hasFDerivAt _

lemma hasJacAt_vprod_snd (x : V (m+n)) :
    HasJacAt (flat (m+n)) (flat n) (fun x => ((vprod m n).symm x).2) (sndMat m n) x := by
  rw [hasJacAt_flat_iff, show (fun x => ((vprod m n).symm x).2) =
    ⇑(matCL _ _ (sndMat m n)) from funext fun x => (sndMat_mulVec x).symm]
  exact ContinuousLinearMap.hasFDerivAt _

variable {M : Mfd m} {N : Mfd n} {ρ : M → ℝ} {σ : N → ℝ}

lemma chartDens_prod (p : M × N) {x} (hx : x ∈ ((M ×ᵐ N).chart p).target) :
    chartDens (M ×ᵐ N) (fun q => ρ q.1 * σ q.2) p x =
      chartDens M ρ p.1 ((vprod m n).symm x).1 * chartDens N σ p.2 ((vprod m n).symm x).2 := by
  unfold chartDens
  rw [chart_prod_symm_apply]
  have hx1 : ((vprod m n).symm x).1 ∈ (M.chart p.1).target := hx.2.1
  have hx2 : ((vprod m n).symm x).2 ∈ (N.chart p.2).target := hx.2.2
  have h1 := (((M.isChart p.1).symm_cdAt hx1).hasJacAt le_rfl).comp (M := flat (m+n)) x
    (hasJacAt_vprod_fst x)
  have h2 := (((N.isChart p.2).symm_cdAt hx2).hasJacAt le_rfl).comp (M := flat (m+n)) x
    (hasJacAt_vprod_snd x)
  rw [mul_mul_mul_comm (ρ _) (abs _) (σ _), ← abs_mul]
  congr 2
  apply det_of_vprod_mulVec
  intro y
  rw [show ⇑((M ×ᵐ N).chart p).symm = _ from funext (chart_prod_symm_apply p)]
  simp only [Function.comp_def] at h1 h2
  rw [(h1.prodMk h2).jac, vstack_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    fstMat_mulVec_vprod, sndMat_mulVec_vprod]

lemma IsVol.prod [MeasurableSpace M] [BorelSpace M] [PolishSpace M]
    [MeasurableSpace N] [BorelSpace N] [PolishSpace N]
    {μ : Measure M} {ν : Measure N} [SFinite μ] [SFinite ν]
    (hM : IsVol M ρ μ) (hN : IsVol N σ ν) :
    IsVol (M ×ᵐ N) (fun p => ρ p.1 * σ p.2) (μ.prod ν) := by
  refine .of_chart (fun _ => mul_pos (hM.pos _) (hN.pos _)) fun p => ?_
  let s := (M.chart p.1).target ×ˢ (N.chart p.2).target
  have ms : MeasurableSet s :=
    (M.chart _).open_target.measurableSet.prod (N.chart _).open_target.measurableSet
  have h : Change volume (((M ×ᵐ N).chart p).target) (vprod m n).symm (fun _ => 1)
      (volume.restrict s) := by
    refine .ofMP ?_ (((M ×ᵐ N).chart p).open_target.measurableSet)
      (vprod m n).symm.continuous.continuousOn (vprod m n).symm.injective.injOn
    rw [show ((M ×ᵐ N).chart p).target = (vprod m n).symm ⁻¹' s from
      Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨trivial,hx⟩⟩]
    exact mp_vprod_symm.restrict_preimage ms
  have k := (hM.change_chart p.1).prod (hN.change_chart p.2)
  rw [Measure.prod_restrict] at k
  rw [show ((M ×ᵐ N).chart p).source =
    (M.chart p.1).source ×ˢ (N.chart p.2).source from
      Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx,trivial⟩⟩]
  exact (k.comp h (fun x hx => hx.2)).congr
    (fun x _ => chart_prod_symm_apply p x)
    fun x hx => (chartDens_prod p hx).trans (one_mul _).symm

end Product

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
