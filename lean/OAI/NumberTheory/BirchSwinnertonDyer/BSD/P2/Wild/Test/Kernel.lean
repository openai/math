module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Test.Sample
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Riesz representation of positive L¹ operators
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Test
open ProbabilityTheory MeasureTheory Set Function Filter Topology
open scoped CompactlySupported

variable {Ω X : Type*} [MeasurableSpace Ω]
variable [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

lemma measurable_compact (ν : Ω → Measure X) [∀ ω, IsLocallyFiniteMeasure (ν ω)]
    (h : ∀ f : C_c(X,ℝ), Measurable fun ω => ∫ x, f x ∂ν ω)
    {s : Set X} (hs : IsCompact s) : Measurable (fun ω => ν ω s) := by
  obtain ⟨b,hb,one⟩ := cutoff hs
  have := hs.isClosed.isOpen_compl.locallyCompactSpace
  let K := CompactExhaustion.choice ↥(sᶜ)
  choose f here away hc r using fun n => exists_continuous_one_zero_of_isCompact hs
    ((K.isCompact n).image continuous_subtype_val).isClosed
    (disjoint_left.mpr (by rintro _ hx ⟨y,_,rfl⟩; exact y.property hx))
  let g (n : ℕ) := b * (⟨f n, hc n⟩ : C_c(X,ℝ))
  apply measurable_of_tendsto_metrizable (fun n => (h (g n)).ennreal_ofReal)
  apply tendsto_pi_nhds.mpr
  intro ω
  rw [← ofReal_measureReal hs.measure_ne_top, ← integral_indicator_one hs.measurableSet]
  apply ENNReal.tendsto_ofReal
  apply tendsto_integral_of_dominated_convergence b
    (fun n => (g n).integrable.1) b.integrable
  · intro n
    filter_upwards with x
    have z : 0 ≤ b x := hb x
    change ‖b x * f n x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg z (r n x).1)]
    exact mul_le_of_le_one_right z (r n x).2
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    change (fun _ => s.indicator 1 x) =ᶠ[atTop] (fun n => b x * f n x)
    by_cases hx : x ∈ s
    · filter_upwards with n
      rw [here n hx, one x hx, indicator_of_mem hx, one_mul]
    · let y : ↥(sᶜ) := ⟨x,hx⟩
      obtain ⟨m,hm⟩ := mem_iUnion.mp (show y ∈ ⋃ m, K m from K.iUnion_eq.symm ▸ mem_univ y)
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [indicator_of_notMem hx, away n ⟨y,K.subset hn hm,rfl⟩, Pi.zero_apply, mul_zero]

lemma kernel_measurable (ν : Ω → Measure X) [∀ ω, IsLocallyFiniteMeasure (ν ω)]
    (h : ∀ f : C_c(X,ℝ), Measurable fun ω => ∫ x, f x ∂ν ω) :
    Measurable ν := by
  have loc {t : Set X} (ht : IsCompact t) : Measurable (fun ω => (ν ω).restrict t) := by
    have key (s : Set X) (hs : IsClosed s) : Measurable (fun ω => (ν ω).restrict t s) := by
      simp_rw [Measure.restrict_apply hs.measurableSet]
      exact measurable_compact ν h (ht.inter_left hs)
    have : ∀ ω, IsFiniteMeasure ((ν ω).restrict t) :=
      fun _ => ⟨by simpa using ht.measure_lt_top⟩
    exact Measurable.measure_of_isPiSystem
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed key
      (key _ isClosed_univ)
  refine Measure.measurable_measure.mpr fun s hs => ?_
  let K := CompactExhaustion.choice X
  have eq (ω) : ν ω s = ⨆ n, (ν ω).restrict (K n) s := by
    simp_rw [Measure.restrict_apply hs]
    rw [← Monotone.measure_iUnion, ← inter_iUnion, K.iUnion_eq, inter_univ]
    exact fun _ _ hn => inter_subset_inter_right _ (K.subset hn)
  simp_rw [eq]
  exact Measurable.iSup fun n => Measure.measurable_measure.mp (loc (K.isCompact n)) _ hs

/-! ### Kernel arithmetic -/

section
variable {Y : Type*} [MeasurableSpace Y] {ξ : Kernel Ω Y} {μ : Measure Ω} {f : Y → ℝ}

public lemma expectation (hf : Integrable f (ξ ∘ₘ μ)) :
    ∫ ω, ∫ y, f y ∂ξ ω ∂μ = ∫ y, f y ∂(ξ ∘ₘ μ) := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact (Kernel.integral_comp hf).symm

public lemma expectation_integrable (hf : Integrable f (ξ ∘ₘ μ)) :
    Integrable (fun ω => ∫ y, f y ∂ξ ω) μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf
  exact hf.integral_comp

def observe (f : Y → ℝ) (hf : Integrable f (ξ ∘ₘ μ)) : Lp ℝ 1 μ :=
  (expectation_integrable hf).toL1 _

lemma observe_ae (hf : Integrable f (ξ ∘ₘ μ)) :
    (observe f hf : Ω → ℝ) =ᵐ[μ] (fun ω => ∫ y, f y ∂ξ ω) :=
  (expectation_integrable hf).coeFn_toL1

lemma contraction {g : Y → ℝ} (hf : Integrable f (ξ ∘ₘ μ)) (hg : Integrable g (ξ ∘ₘ μ)) :
    dist (observe f hf) (observe g hg) ≤ ∫ y, ‖f y - g y‖ ∂(ξ ∘ₘ μ) := by
  rw [L1.dist_eq_integral_dist, ← expectation (f := fun y => ‖f y - g y‖) (hf.sub hg).norm]
  simp_rw [dist_eq_norm]
  apply integral_mono_ae (((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).norm)
    (expectation_integrable (hf.sub hg).norm)
  filter_upwards [observe_ae hf, observe_ae hg,
    Measure.ae_integrable_of_integrable_comp hf, Measure.ae_integrable_of_integrable_comp hg]
    with ω e e' i i'
  rw [Pi.sub_apply, e, e', ← integral_sub i i']
  exact norm_integral_le_integral_norm _

end

variable (γ : Measure X) [IsLocallyFiniteMeasure γ]

def test : C_c(X,ℝ) →ₚ[ℝ] Lp ℝ 1 γ where
  toFun f := f.integrable.toL1 _
  map_add' f g := Integrable.toL1_add _ _ f.integrable g.integrable
  map_smul' r f := Integrable.toL1_smul _ f.integrable r
  monotone' := by
    intro f g h
    rw [← Lp.coeFn_le]
    filter_upwards [(f.integrable (μ := γ)).coeFn_toL1, (g.integrable (μ := γ)).coeFn_toL1] with x e e'
    exact e.trans_le ((h x).trans_eq e'.symm)

lemma ae_test (f : C_c(X,ℝ)) : (test γ f : X → ℝ) =ᵐ[γ] f := f.integrable.coeFn_toL1

variable {γ} {μ : Measure Ω}
variable (D : Lp ℝ 1 γ →L[ℝ] Lp ℝ 1 μ)
variable (mass : ∀ f, ∫ ω, D f ω ∂μ = ∫ x, f x ∂γ)

def OnTests (ξ : Kernel Ω X) : Prop :=
  ∀ f : C_c(X,ℝ), (D (test γ f) : Ω → ℝ) =ᵐ[μ] (fun ω => ∫ x, f x ∂ξ ω)

include mass in
lemma mean {ξ : Kernel Ω X} (hlf : ∀ ω, IsLocallyFiniteMeasure (ξ ω)) (repr : OnTests D ξ) :
    ξ ∘ₘ μ = γ := by
  have : IsFiniteMeasureOnCompacts (ξ ∘ₘ μ) := by
    refine ⟨fun s hs => ?_⟩
    obtain ⟨f,hf,h⟩ := cutoff hs
    have i : Integrable f (ξ ∘ₘ μ) := by
      refine (Measure.integrable_comp_iff f.continuous.aestronglyMeasurable).mpr
        ⟨Eventually.of_forall fun ω => f.integrable, ?_⟩
      have e (x) : ‖f x‖ = f x := Real.norm_of_nonneg (hf x)
      change Integrable (fun ω => ∫ x, ‖f x‖ ∂ξ ω) μ
      simp_rw [e]
      exact (L1.integrable_coeFn _).congr (repr f)
    exact (measure_mono (fun x hx => show 1 ≤ f x from (h x hx).ge)).trans_lt
      (i.measure_ge_lt_top one_pos)
  have : IsLocallyFiniteMeasure (ξ ∘ₘ μ) := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  rw [← expectation f.integrable, ← integral_congr_ae (repr f), mass]
  exact integral_congr_ae (ae_test γ f)

lemma represent {ξ : Kernel Ω X} (repr : OnTests D ξ) (mean : ξ ∘ₘ μ = γ)
    (f : Lp ℝ 1 γ) (g : X → ℝ) (hg : (f : X → ℝ) =ᵐ[γ] g) :
    (D f : Ω → ℝ) =ᵐ[μ] (fun ω => ∫ x, g x ∂ξ ω) := by
  have i : Integrable g γ := (L1.integrable_coeFn f).congr hg
  have i' : Integrable g (ξ ∘ₘ μ) := mean.symm ▸ i
  suffices D f = observe g i' by rw [this]; exact observe_ae i'
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  refine (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨δ,hδ,cont⟩ := Metric.continuous_iff.mp D.continuous f (ε/2) (by positivity)
  obtain ⟨a,ka,b,ca,_⟩ := i.exists_hasCompactSupport_integral_sub_le
    (by positivity : 0 < min (δ/2) (ε/2))
  let F : C_c(X,ℝ) := ⟨⟨a,ca⟩, ka⟩
  have I : Integrable F (ξ ∘ₘ μ) := by rw [mean]; exact F.integrable
  have eq : D (test γ F) = observe F I := Lp.ext ((repr F).trans (observe_ae I).symm)
  have d : dist f (test γ F) < δ := by
    rw [L1.dist_eq_integral_dist]
    refine lt_of_eq_of_lt (integral_congr_ae ?_) (((le_min_iff.mp b).1).trans_lt (half_lt_self hδ))
    filter_upwards [hg, ae_test γ F] with x e e'
    rw [dist_eq_norm, e, e']
    rfl
  have d₁ := cont _ (by rwa [dist_comm] : dist (test γ F) f < δ)
  have d₂ : dist (observe g i') (D (test γ F)) ≤ ε/2 := by
    rw [eq]
    refine (contraction i' I).trans ?_
    rw [mean]
    exact (le_min_iff.mp b).2
  refine (dist_triangle _ (D (test γ F)) _).trans ?_
  rw [dist_comm (D f), dist_comm _ (observe g i')]
  exact (add_le_add d₁.le d₂).trans (by simp)

/-- Simultaneous kernel representation of a positive L¹ operator preserving integrals. -/
public theorem kernel
    (mono : Monotone D) (cost : ∀ f, ∫ ω, D f ω ∂μ = ∫ x, f x ∂γ) :
    ∃ ξ : Kernel Ω X,
      (∀ ω, IsLocallyFiniteMeasure (ξ ω)) ∧ ξ ∘ₘ μ = γ ∧
      ∀ (f : Lp ℝ 1 γ) (g : X → ℝ), (f : X → ℝ) =ᵐ[γ] g →
        (D f : Ω → ℝ) =ᵐ[μ] (fun ω => ∫ x, g x ∂ξ ω) := by
  obtain ⟨B,hB⟩ := versions ((PositiveLinearMap.mk D.toLinearMap mono).comp (test γ))
  let ν (ω) := RealRMK.rieszMeasure (B ω)
  have lf : ∀ ω, IsLocallyFiniteMeasure (ν ω) := by unfold ν; infer_instance
  have e (ω) (f : C_c(X,ℝ)) : ∫ x, f x ∂ν ω = B ω f := RealRMK.integral_rieszMeasure _ _
  have meas := kernel_measurable ν (fun f => by simp_rw [e]; exact (hB f).1)
  let ξ : Kernel Ω X := ⟨ν,meas⟩
  have repr : OnTests D ξ := fun f =>
    (hB f).2.trans (Eventually.of_forall fun ω => (e ω f).symm)
  have avg := mean D cost lf repr
  exact ⟨ξ, lf, avg, represent D repr avg⟩

/-- Version when only locally finite on an open subspace of full measure. -/
public theorem kernelOn {ν : Measure X} {s : Set X} (hs : IsOpen s) (hne : s.Nonempty)
    (full : s ∈ ae ν) (lf : ∀ K, IsCompact K → K ⊆ s → ν K < ⊤)
    (A : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ) (mono : Monotone A)
    (cost : ∀ f, ∫ ω, A f ω ∂μ = ∫ x, f x ∂ν) :
    ∃ ξ : Kernel Ω X,
      (∀ ω K, IsCompact K → K ⊆ s → ξ ω K < ⊤) ∧ (∀ ω, ξ ω sᶜ = 0) ∧
      ξ ∘ₘ μ = ν ∧
      ∀ (f : Lp ℝ 1 ν) (g : X → ℝ), (f : X → ℝ) =ᵐ[ν] g →
        (A f : Ω → ℝ) =ᵐ[μ] (fun ω => ∫ x, g x ∂ξ ω) := by
  have := hs.locallyCompactSpace
  let v : s → X := Subtype.val
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe hs.measurableSet
  obtain ⟨r,hr,e⟩ := hv.exists_measurable_extend measurable_id (fun _ => hne.coe_sort)
  have e' : v ∘ r =ᵐ[ν] id := by
    filter_upwards [full] with x hx
    exact congrArg v (congrFun e ⟨x,hx⟩)
  let m := ν.map r
  have R : MeasurePreserving r ν m := ⟨hr,rfl⟩
  have V : MeasurePreserving v m ν := by
    refine ⟨hv.measurable, ?_⟩
    unfold m
    rw [Measure.map_map hv.measurable hr, Measure.map_congr e', Measure.map_id]
  have : IsFiniteMeasureOnCompacts m := by
    refine ⟨fun K hK => ?_⟩
    have c := hK.image continuous_subtype_val
    have p := V.measure_preimage c.measurableSet.nullMeasurableSet
    rw [preimage_image_eq _ hv.injective] at p
    exact p.trans_lt (lf _ c (by rintro _ ⟨x,_,rfl⟩; exact x.property))
  have : IsLocallyFiniteMeasure m := isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  let pull := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ r R).toContinuousLinearMap
  have pull_ae (f) : (pull f : X → ℝ) =ᵐ[ν] f ∘ r := Lp.coeFn_compMeasurePreserving f R
  have mp : Monotone pull := by
    intro f g hfg
    rw [← Lp.coeFn_le]
    filter_upwards [pull_ae f, pull_ae g,
      ae_of_ae_map hr.aemeasurable ((Lp.coeFn_le _ _).mpr hfg)] with x hx hy hxy
    rwa [hx,hy]
  have pCost (f) : ∫ ω, A (pull f) ω ∂μ = ∫ y, f y ∂m := by
    rw [cost, integral_congr_ae (pull_ae f)]
    exact (integral_map hr.aemeasurable (Lp.stronglyMeasurable f).aestronglyMeasurable).symm
  obtain ⟨η,hlf,avg,repr⟩ := kernel (A.comp pull) (mono.comp mp) pCost
  refine ⟨η.map v, ?_, ?_, ?_, ?_⟩
  · intro ω K hK h
    rw [Kernel.map_apply' _ hv.measurable _ hK.measurableSet]
    apply IsCompact.measure_lt_top
    apply IsInducing.isCompact_iff (f := v) .subtypeVal |>.mpr
    rwa [image_preimage_eq_of_subset (by simpa [v] using h)]
  · intro ω
    rw [Kernel.map_apply' _ hv.measurable _ hs.measurableSet.compl,
      show v ⁻¹' sᶜ = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun x h => h x.property), measure_empty]
  · rw [← Measure.map_comp _ _ hv.measurable, avg, V.map_eq]
  · intro f g hg
    let F := Lp.compMeasurePreserving v V f
    have hF : (F : s → ℝ) =ᵐ[m] f ∘ v := Lp.coeFn_compMeasurePreserving f V
    have h : pull F = f := by
      refine Lp.ext ((pull_ae _).trans ?_)
      filter_upwards [R.quasiMeasurePreserving.ae hF, e'] with x hx he
      exact hx.trans (congrArg f he)
    rw [← h]
    refine (repr F (g ∘ v) (hF.trans (V.quasiMeasurePreserving.ae hg))).trans ?_
    filter_upwards with ω
    rw [Kernel.map_apply _ hv.measurable, hv.integral_map]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Test
