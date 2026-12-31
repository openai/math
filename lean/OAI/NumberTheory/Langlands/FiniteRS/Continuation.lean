module

public import OAI.NumberTheory.Langlands.FiniteRS.Pivot
public import Mathlib.Order.Filter.Cocardinal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Langlands.FiniteRS.Rational
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Cardinality

/-! # Tools for meromorphic continuation -/

/-!
## Continuation filters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open Filter Topology

lemma cocount_punctured {p : ℂ → Prop} (h : ∀ z, ∀ᶠ w in 𝓝[≠] z, p w) :
    ∀ᶠ z in cocountable, p z := by
  refine mem_cocountable.mpr (IsLindelof.countable_of_isDiscrete
    (isLindelof_iff_lindelofSpace.mpr inferInstance) ?_)
  rw [isDiscrete_iff_nhdsNE]
  exact fun z _ => by rw [inf_principal_eq_bot, compl_compl]; exact h z

lemma cocount_reg (f : Mer) : ∀ᶠ s in cocountable, f ∈ Mer.Reg s :=
  cocount_punctured (Mer.eventually_reg f)

lemma cocount_ne {f : Mer} (h : f ≠ 0) : ∀ᶠ s in cocountable, f s ≠ 0 :=
  cocount_punctured (Mer.eventually_ne_zero h)

lemma cocount_tend {f : ℂ → ℂ} (h : Function.Injective f) :
    Tendsto f cocountable cocountable :=
  fun _ hs => mem_cocountable.mpr ((mem_cocountable.mp hs).preimage h)

lemma mer_ext {l : Filter ℂ} (hl : (l ⊓ cocountable).NeBot)
    {f g : Mer} (h : ∀ᶠ s in l, f s = g s) : f = g := by
  by_contra! hn
  have ne := cocount_ne (sub_ne_zero.mpr hn)
  obtain ⟨s,e,hf,hg,hs⟩ := ((h.filter_mono inf_le_left).and
    (((cocount_reg f).and ((cocount_reg g).and ne)).filter_mono inf_le_right)).exists
  apply hs
  rw [Mer.sub_apply hf hg, e, sub_self]

private lemma half_neBot (l : Filter ℝ) [l.NeBot] : (comap Complex.re l ⊓ cocountable).NeBot := by
  rw [inf_neBot_iff]
  rintro s ⟨u,hu,h⟩ t ht
  obtain ⟨x,hx⟩ := nonempty_of_mem hu
  by_contra hn
  apply Set.not_countable_univ (α := ℝ)
  exact ((mem_cocountable.mp ht).preimage (f := Complex.mk x)
    (fun _ _ e => congrArg Complex.im e)).mono fun y _ he => hn ⟨⟨x,y⟩, h hx, he⟩

lemma left_neBot : (leftHalf ⊓ cocountable).NeBot := half_neBot _
lemma right_neBot : (rightHalf ⊓ cocountable).NeBot := half_neBot _

def goodLeft := leftHalf ⊓ cocountable

lemma good_left : goodLeft ≤ leftHalf := inf_le_left
lemma good_cocount : goodLeft ≤ cocountable := inf_le_right

instance : goodLeft.NeBot := left_neBot

lemma good_reg (f : Mer) : ∀ᶠ s in goodLeft, f ∈ Mer.Reg s :=
  (cocount_reg f).filter_mono good_cocount

lemma good_ext {f g : Mer} (h : ∀ᶠ s in goodLeft, f s = g s) : f = g :=
  mer_ext (by rw [inf_of_le_left good_cocount]; infer_instance) h

lemma eventually_left (a : ℝ) : ∀ᶠ s in leftHalf, s.re < a :=
  tendsto_comap.eventually (eventually_lt_atBot a)

lemma eventually_right (a : ℝ) : ∀ᶠ s in rightHalf, a < s.re :=
  tendsto_comap.eventually (eventually_gt_atTop a)

lemma left_reflect (z : ℂ) : Tendsto (z - ·) leftHalf rightHalf := by
  refine tendsto_comap_iff.mpr (tendsto_atTop.mpr fun a => ?_)
  exact (eventually_left (z.re - a)).mono fun s hs => by
    rw [Function.comp_apply, Complex.sub_re]; linarith

lemma right_reflect (z : ℂ) : Tendsto (z - ·) rightHalf leftHalf := by
  refine tendsto_comap_iff.mpr (tendsto_atBot.mpr fun a => ?_)
  exact (eventually_right (z.re - a)).mono fun s hs => by
    rw [Function.comp_apply, Complex.sub_re]; linarith

open _root_.MeasureTheory

lemma cont_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter ℂ}
    {f : ℂ → X → ℂ} {z : Mer} (hl : (l ⊓ cocountable).NeBot)
    (h : ∀ᶠ s in l, Value μ f z s) : cont l μ f = z := by
  have hx : ∃ w, ∀ᶠ s in l, Value μ f w s := ⟨z,h⟩
  rw [cont, dite_eq_left hx]
  exact mer_ext hl ((hx.choose_spec.and h).mono fun _ hh => hh.1.eq.trans hh.2.eq.symm)

end OAI.NumberTheory.Langlands.FiniteRS

end
end

/-!
## Locally constant quadrature on compact sets
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory

section

variable {X : Type*} {Y : Type} [TopologicalSpace X]

lemma lc_image {f : X → Y} (h : IsLocallyConstant f) {s} (hs : IsCompact s) :
    (f '' s).Finite :=
  letI := isCompact_iff_compactSpace.mp hs
  ((h.comp_continuous (continuous_subtype_val (p := (· ∈ s)))).range_finite).subset
    (by rintro _ ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Integration for everything factoring through a locally constant map on a compact set,
with samples fixed independently of the integrand. -/
lemma quadrature {f : X → Y} (h : IsLocallyConstant f)
    {s : Set X} (hs : IsCompact s) (hsm : MeasurableSet s)
    (μ : Measure X) (hm : μ s ≠ ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (w : ι → ℂ),
      (∀ i, x i ∈ s) ∧ ∀ g : X → ℂ, (∀ a b, f a = f b → g a = g b) →
        ∫ t in s, g t ∂μ = ∑ i, w i * g (x i) := by

  classical
  let I := f '' s
  let : Fintype I := (lc_image h hs).fintype
  choose x hx he using show ∀ i : I, ∃ a ∈ s, f a = i.val from fun i => i.property
  let S (i : I) := f ⁻¹' {i.val}
  have hS (i) : MeasurableSet (S i) := (h _).measurableSet
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hm.lt_top⟩
  refine ⟨I, inferInstance, x, fun i => (μ.restrict s).real (S i), hx, fun g hg => ?_⟩
  let F (i : I) := (S i).indicator fun _ => g (x i)
  calc ∫ t in s, g t ∂μ
    _ = ∫ t in s, ∑ i, F i t ∂μ := by
      refine integral_congr_ae ((ae_restrict_mem hsm).mono fun t ht => ?_)
      dsimp only
      let j : I := ⟨f t, t, ht, rfl⟩
      rw [Fintype.sum_eq_single j]
      · exact (hg _ _ (he j).symm).trans
          (Set.indicator_of_mem (show t ∈ S j from rfl) (fun _ => g (x j))).symm
      · exact fun i hi => Set.indicator_of_notMem (show t ∉ S i from
          fun h => hi (show j = i from Subtype.ext h).symm) _
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (integrable_const _).indicator (hS i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_indicator (hS i), setIntegral_const, Complex.real_smul]

end

lemma integrable_prod_lc_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {f : X × Y → ℂ} (hf : Measurable f)
    (hl : IsLocallyConstant (fun y x => f (x,y))) {s} (hs : IsCompact s)
    (h : ∀ y ∉ s, ∀ x, f (x,y) = 0)
    (hi : ∀ y, Integrable (fun x => f (x,y)) μ) :
    Integrable f (μ.prod ν) := by
  rw [integrable_prod_iff' hf.aestronglyMeasurable]
  refine ⟨.of_forall hi, Continuous.integrable_of_hasCompactSupport ?_ ?_⟩
  · exact (hl.comp (fun g => ∫ x, ‖g x‖ ∂μ)).continuous
  · refine .of_support_subset_isCompact hs fun y hy => ?_
    by_contra hn
    apply hy
    simp [h y hn]

end OAI.NumberTheory.Langlands.FiniteRS

end
end

/-!
## Continuing a locally constant integral
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- If each pointwise family continues rationally, and the family is compactly
supported in x and locally constant there, then the integral continues rationally. -/
lemma continue_lc (q : ℕ) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f : X → ℂ → ℂ) (hf : IsLocallyConstant f)
    {S : Set X} (hS : IsCompact S) (hs : ∀ x ∉ S, ∀ z, f x z = 0)
    (P D : ℂ → Prop)
    (h : ∀ x, ∃ w ∈ rational q, (∀ z, P z → w ∈ Mer.Reg z) ∧
        (∀ z, D z → w ∈ Mer.Reg z ∧ w z = f x z)) :
    ∃ w ∈ rational q, (∀ z, P z → w ∈ Mer.Reg z) ∧
        (∀ z, D z → w ∈ Mer.Reg z ∧ w z = ∫ x, f x z ∂μ) := by
  obtain ⟨ι,_,x,c,_,hq⟩ := quadrature hf hS hS.measurableSet μ hS.measure_lt_top.ne
  choose w hw hr he using fun i => h (x i)

  refine ⟨∑ i, Mer.const (c i) * w i,
    sum_mem fun i _ => mul_mem (const_mem_rational q _) (hw i),
    fun z hz => sum_mem fun i _ => mul_mem (Mer.const_mem_Reg _ _) (hr i z hz),
    fun z hz => ?_⟩
  have hm (i) : Mer.const (c i) * w i ∈ Mer.Reg z :=
    mul_mem (Mer.const_mem_Reg _ _) (he i z hz).1
  refine ⟨sum_mem fun _ _ => hm _, ?_⟩
  rw [Mer.sum_apply (fun _ _ => hm _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) (fun x hx => hs x hx z),
    hq _ (fun _ _ hh => congrFun hh z)]
  exact Finset.sum_congr rfl fun i _ => by rw [Mer.const_mul_apply, (he i z hz).2]

end OAI.NumberTheory.Langlands.FiniteRS
