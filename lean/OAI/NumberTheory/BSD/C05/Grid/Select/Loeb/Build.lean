module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Core
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support

/-!
# Construction of a probability law realizing ultralimits
-/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
namespace OAI.NumberTheory.BSD.C05

open scoped NNReal ENNReal

namespace Loeb

section
variable (S : Samples)

local notation "X" => Ultrafilter S.Space
local notation "C" => CompactlySupportedContinuousMap X ℝ

def eval (f : C) : ℝ := sampleFilter.limUnder (S.expect (fun w => f (pure w)))

lemma eval_spec (f : C) :
    Tendsto (S.expect (fun w => f (pure w))) sampleFilter (𝓝 (eval S f)) := by
  let a := S.expect (fun w => f (pure w))
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  simp only [Set.mem_univ, forall_true_left, Real.norm_eq_abs, abs_le] at hK
  have ha (n : ℕ) : a n ∈ Set.Icc (-K) K := by
    constructor
    · simpa only [S.expect_const] using! S.expect_mono (fun w => (hK (pure w)).1) n
    · simpa only [S.expect_const] using! S.expect_mono (fun w => (hK (pure w)).2) n
  have hmem : Set.Icc (-K) K ∈ (hyperfilter ℕ).map a := by
    change ∀ᶠ n in sampleFilter, a n ∈ _
    exact .of_forall ha
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  exact tendsto_nhds_limUnder ⟨x, hx⟩

def func : C →ₚ[ℝ] ℝ where
  toFun := eval S
  map_add' f g := tendsto_nhds_unique (eval_spec S _) <|
    ((eval_spec S f).add (eval_spec S g)).congr <|
      fun n => (S.expect_add _ _ n).symm
  map_smul' c f := tendsto_nhds_unique (eval_spec S _) <|
    ((eval_spec S f).const_mul c).congr <|
      fun n => (S.expect_const_mul _ _ n).symm
  monotone' _ _ h := le_of_tendsto_of_tendsto' (eval_spec S _) (eval_spec S _) <|
    S.expect_mono (fun _ => h _)

lemma exists_measure [MeasurableSpace X] [BorelSpace X] :
    ∃ μ : Measure X, μ.Regular ∧ IsProbabilityMeasure μ ∧
      ∀ (f : X → ℝ), Continuous f →
        Tendsto (S.expect (fun w => f (pure w))) sampleFilter (𝓝 (∫ x, f x ∂μ)) := by
  let μ := RealRMK.rieszMeasure (func S)
  have h (f : X → ℝ) (hf : Continuous f) :
      Tendsto (S.expect (fun w => f (pure w))) sampleFilter (𝓝 (∫ x, f x ∂μ)) := by
    let f' : C := ⟨⟨f, hf⟩, HasCompactSupport.of_compactSpace _⟩
    change Tendsto _ _ (𝓝 (∫ x, f' x ∂(RealRMK.rieszMeasure _)))
    rw [RealRMK.integral_rieszMeasure]
    exact eval_spec S f'
  refine ⟨μ, inferInstance, ⟨?_⟩, h⟩
  have h' := h (fun _ => 1) continuous_const
  rw [integral_const, smul_eq_mul, mul_one] at h'
  have h1 : μ.real Set.univ = 1 :=
    tendsto_nhds_unique h' (tendsto_const_nhds.congr fun n => (S.expect_const _ n).symm)
  simpa using congrArg ENNReal.ofReal h1

end

universe u

section
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
variable (μ : Measure X) [μ.Regular]

lemma support_mem : μ.support ∈ ae μ := by
  classical
  change μ μ.supportᶜ = 0
  by_contra h
  obtain ⟨K, hK, hc, hpos⟩ := Measure.isOpen_compl_support.exists_lt_isCompact (pos_iff_ne_zero.mpr h)
  have hx (x : X) (hx : x ∈ K) : ∃ U ∈ 𝓝 x, μ U = 0 :=
    Measure.notMem_support_iff_exists.mp (hK hx)
  choose! U hU hu using hx
  obtain ⟨t, ht, hcov⟩ := hc.elim_nhds_subcover U hU
  refine hpos.not_ge ((measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_))
  exact le_of_eq (Finset.sum_eq_zero fun x hx => hu x (ht x hx))

variable [BorelSpace X] [IsProbabilityMeasure μ]

lemma exists_full (s : Set X) (hs : MeasurableSet s) (ha : s ∈ ae μ) :
    ∃ (P : OpenProb.{u}) (i : P.Ω → X), Continuous i ∧ (∀ x, i x ∈ s) ∧
      (∀ g : X → ℝ, (∫ x, g (i x) ∂P.μ) = ∫ x, g x ∂μ) := by
  let t := s ∩ μ.support
  have hm : MeasurableSet t := hs.inter Measure.isClosed_support.measurableSet
  let ν : Measure t := Measure.comap Subtype.val μ
  have he : ν.map Subtype.val = μ :=
    (map_comap_subtype_coe hm _).trans (Measure.restrict_eq_self_of_ae_mem
      (inter_mem ha (support_mem μ)))
  have emb := MeasurableEmbedding.subtype_coe hm
  have hν (A : Set X) : ν (Subtype.val ⁻¹' A) = μ A := by rw [← emb.map_apply, he]
  have : IsProbabilityMeasure ν := ⟨(hν Set.univ).trans measure_univ⟩
  have : ν.IsOpenPosMeasure := by
    constructor
    intro U hU hne
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x,hx⟩ := hne
    rw [hν]
    exact ((Measure.mem_support_iff_forall _).mp x.2.2 _ (hV.mem_nhds hx)).ne'
  refine ⟨{ Ω := t, μ := ν }, Subtype.val, continuous_subtype_val, fun x => x.2.1, fun g => ?_⟩
  change (∫ x : t, g x ∂ν) = _
  rw [← emb.integral_map, he]

end

/-- We can keep an observable with bounded first moments finite
at every point in the limit. -/
public theorem exists_bounded (S : Samples.{u}) (b : S.Space → ℝ) (hn : ∀ w, 0 ≤ b w)
    {C : ℝ} (h : ∀ᶠ n in sampleFilter, S.expect b n ≤ C) :
    ∃ (P : OpenProb.{u}) (L : Loeb S P),
      ∀ x, ∃ K : ℝ, ∀ᶠ w in (L.point x).toFilter, b w ≤ K := by
  classical
  borelize (Ultrafilter S.Space)
  obtain ⟨μ, hr, hp, hu⟩ := exists_measure S
  let T (K : ℝ) := {x : Ultrafilter S.Space | {w | b w ≤ K} ∈ x}
  have hT (K : ℝ) : IsClopen (T K) := ⟨ultrafilter_isClosed_basic _, ultrafilter_isOpen_basic _⟩
  have hm (K : ℝ) : μ.real (T K)ᶜ * K ≤ C := by
    let g := (T K)ᶜ.indicator (fun _ => K)
    have ht := hu g ((hT K).compl.continuous_indicator continuous_const)
    unfold g at ht
    rw [integral_indicator_const K (hT K).compl.isOpen.measurableSet, smul_eq_mul] at ht
    refine le_of_tendsto ht (h.mono fun n h' => le_trans (S.expect_mono (g := b) ?_ _) h')
    intro w
    by_cases hw : pure w ∈ (T K)ᶜ
    · rw [Set.indicator_of_mem hw]
      have : ¬ b w ≤ K := hw
      exact le_of_not_ge this
    · rw [Set.indicator_of_notMem hw]
      exact hn w
  let t := ⋃ K, T K
  have ht : IsOpen t := isOpen_iUnion fun K => (hT K).isOpen
  have ha : t ∈ ae μ := by
    change μ tᶜ = 0
    by_contra h'
    have hp : 0 < μ.real tᶜ := ENNReal.toReal_pos h' (measure_ne_top _ _)
    obtain ⟨K, hK⟩ := exists_gt (max 0 (C / μ.real tᶜ))
    have hpos : 0 < K := (le_max_left ..).trans_lt hK
    have hlt : C < μ.real tᶜ * K :=
      (div_lt_iff₀' hp).mp ((le_max_right ..).trans_lt hK)
    refine hlt.not_ge (le_trans (mul_le_mul_of_nonneg_right ?_ hpos.le) (hm K))
    exact measureReal_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion _ _))
  obtain ⟨P, i, hi, hmem, he⟩ := exists_full μ t ht.measurableSet ha
  refine ⟨P, ⟨i, hi, ?_⟩, fun x => Set.mem_iUnion.mp (hmem x)⟩
  intro f hf
  rw [he]
  exact hu f hf

end Loeb
end OAI.NumberTheory.BSD.C05
