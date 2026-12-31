module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Probability.Kernel.Disintegration.Integral
import OAI.NumberTheory.Langlands.MeasureExt

/-!
# A positive extension principle with prescribed marginal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory MeasureTheory ProbabilityTheory
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X]

structure KernelTests (μ : Measure ℝ) (R : (ℝ × X → ℂ) → ℂ → Prop) : Prop where
  add {F u G v} : R F u → R G v → R (F+G) (u+v)
  smul (c : ℂ) {F u} : R F u → R (c • F) (c*u)
  scalar {f : ℝ → ℂ} : ContDiff ℝ ∞ f → HasCompactSupport f →
    R (fun z ↦ f z.1) (∫ x, f x ∂μ)
  positive {F u} : R F u → (∀ z, 0 ≤ (F z).re) → 0 ≤ u.re
  regular {F u} : R F u → Continuous F ∧ HasCompactSupport F

namespace KernelTests

open scoped CompactlySupported

variable {μ : Measure ℝ} {R : (ℝ × X → ℂ) → ℂ → Prop} (k : KernelTests μ R)


private lemma extend {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] (r : E → ℝ → Prop)
    (zero : r 0 0) (add : ∀ {x u y v}, r x u → r y v → r (x+y) (u+v))
    (smul : ∀ c : ℝ, ∀ {x u}, r x u → r (c • x) (c*u))
    (pos : ∀ {x u}, r x u → 0 ≤ x → 0 ≤ u)
    (dense : ∀ y, ∃ x u, r x u ∧ 0 ≤ x+y) :
    ∃ L : E →ₚ[ℝ] ℝ, ∀ x u, r x u → L x = u := by
  have cmp {x u v} (hu : r x u) (hv : r x v) : v ≤ u := by
    simpa [← sub_eq_add_neg] using pos (add hu (smul (-1) hv)) (by simp)
  have uniq {x u v} (hu : r x u) (hv : r x v) := le_antisymm (cmp hv hu) (cmp hu hv)
  let s : Submodule ℝ E :=
    { carrier := {x | ∃ u, r x u}
      zero_mem' := ⟨_,zero⟩
      add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,g⟩; exact ⟨_,add h g⟩
      smul_mem' := by rintro c _ ⟨_,h⟩; exact ⟨_,smul c h⟩ }
  choose f hf using show ∀ x : s, ∃ u, r x u from fun x ↦ x.property

  let F : E →ₗ.[ℝ] ℝ := ⟨s, {
    toFun := f
    map_add' x y := uniq (hf _) (add (hf x) (hf y))
    map_smul' c x := uniq (hf _) (smul c (hf x)) }⟩
  obtain ⟨L,e,h⟩ := riesz_extension (PointedCone.positive ℝ E) F
    (fun x ↦ pos (hf x)) (fun y ↦ by
      obtain ⟨x,u,hx,hy⟩ := dense y
      exact ⟨⟨x,⟨u,hx⟩⟩,hy⟩)
  exact ⟨⟨L, (monotone_iff_map_nonneg L).mpr (fun _ ↦ h _)⟩,
    fun x u hx ↦ (e ⟨x,⟨u,hx⟩⟩).trans (uniq (hf _) hx)⟩

include k

private lemma continuous_extension :
    ∃ L : ((ℝ × X) →C_c ℝ) →ₚ[ℝ] ℝ, ∀ F u, R F u →
      ∃ f : (ℝ × X) →C_c ℝ, (∀ z, f z = (F z).re) ∧ L f = u.re := by
  let r (f : (ℝ × X) →C_c ℝ) (x : ℝ) :=
    ∃ F u, R F u ∧ (∀ z, f z = (F z).re) ∧ x = u.re
  have lift {F u} (h : R F u) :
      ∃ f : (ℝ × X) →C_c ℝ, ∀ z, f z = (F z).re :=
    ⟨⟨⟨_, Complex.continuous_re.comp (k.regular h).1⟩, (k.regular h).2.comp_left (g := Complex.re) rfl⟩,
      fun _ ↦ rfl⟩
  have : PosSMulMono ℝ ((ℝ × X) →C_c ℝ) :=
    ⟨fun _ ha _ _ h z ↦ mul_le_mul_of_nonneg_left (h z) ha⟩
  refine (extend r ?_ ?_ ?_ ?_ ?_).elim ?_
  case refine_6 =>
    rintro L hL
    refine ⟨L,fun _ _ h ↦ ?_⟩
    obtain ⟨f,e⟩ := lift h
    exact ⟨f,e,hL _ _ ⟨_,_,h,e,rfl⟩⟩
  · exact ⟨_,_,k.scalar (f := fun _ ↦ 0) contDiff_const HasCompactSupport.zero,fun _ ↦ rfl,by simp⟩
  · rintro _ _ _ _ ⟨_,_,h,e,rfl⟩ ⟨_,_,g,d,rfl⟩
    exact ⟨_,_,k.add h g, fun _ ↦ by simp [e,d],rfl⟩
  · rintro c _ _ ⟨_,_,h,e,rfl⟩
    exact ⟨_,_,k.smul c h, fun _ ↦ by simp [e],by simp⟩
  · rintro _ _ ⟨_,_,h,e,rfl⟩ hn
    exact k.positive h fun z ↦ (hn z).trans_eq (e z)
  · intro g
    obtain ⟨a,ha⟩ := (g.hasCompactSupport.image continuous_fst.abs).bddAbove
    let φ : ContDiffBump (0:ℝ) := ⟨max 1 a,max 1 a + 1, by positivity, by linarith⟩
    obtain ⟨C,hC⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
    have h := k.scalar (f := fun x ↦ ((C * φ x : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul φ.contDiff))
      (φ.hasCompactSupport.comp_left (g := fun t ↦ ((C*t : ℝ) : ℂ)) (by simp))
    obtain ⟨f,e⟩ := lift h
    refine ⟨f,_,⟨_,_,h,e,rfl⟩,fun z ↦ ?_⟩
    change 0 ≤ f z + g z
    rw [e,Complex.ofReal_re]
    by_cases hz : g z = 0
    · rw [hz,add_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hC z)) φ.nonneg
    · rw [φ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall,Real.dist_eq, sub_zero]
        exact (ha ⟨_,subset_closure hz,rfl⟩).trans (le_max_right ..)), mul_one]
      linarith [neg_le_abs (g z), show |g z| ≤ C from hC z]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [Nonempty X] [IsFiniteMeasure μ]

theorem exists_kernel : ∃ K : Kernel ℝ X, IsMarkovKernel K ∧
    ∀ F u, R F u → (∫ t, ∫ x, F (t,x) ∂K t ∂μ) = u := by
  obtain ⟨L,hL⟩ := k.continuous_extension
  let ν := RealRMK.rieszMeasure L
  have val {F u} (h : R F u) : (∫ z, F z ∂ν) = u := by
    have re {F u} (h : R F u) : (∫ z, F z ∂ν).re = u.re := by
      obtain ⟨f,hf,r⟩ := hL _ _ h
      rw [← r, ← RealRMK.integral_rieszMeasure]
      exact (integral_re
        ((k.regular h).1.integrable_of_hasCompactSupport (k.regular h).2)).symm.trans
          (integral_congr_ae (.of_forall fun z ↦ (hf z).symm))
    refine Complex.ext (re h) ?_
    simpa [integral_const_mul] using re (k.smul Complex.I h)

  have marg : ν.fst = μ := by
    have : IsLocallyFiniteMeasure ν.fst := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
      refine ⟨K,hx,?_⟩
      rw [Measure.fst_apply hK.measurableSet]
      refine lt_of_le_of_lt (measure_mono ?_) (hK.prod isCompact_univ).measure_lt_top
      exact fun z hz ↦ ⟨hz,trivial⟩
    apply Measure.ext_of_integral_contDiff
    intro f hf hc
    have a := val (k.scalar (Complex.ofRealCLM.contDiff.comp hf)
      (hc.comp_left (g := ((↑) : ℝ → ℂ)) rfl))
    rw [Measure.fst,integral_map measurable_fst.aemeasurable hf.continuous.aestronglyMeasurable]
    simpa [Function.comp_def, integral_complex_ofReal] using a
  have : IsFiniteMeasure ν := ⟨by
    simpa [Measure.fst_apply] using
      (show ν.fst Set.univ < ⊤ by rw [marg]; exact measure_lt_top _ _)⟩
  let := TopologicalSpace.metrizableSpaceMetric X
  refine ⟨ν.condKernel,inferInstance,fun F u h ↦ ?_⟩
  rw [← marg, Measure.integral_condKernel
    ((k.regular h).1.integrable_of_hasCompactSupport (k.regular h).2)]
  exact val h

end KernelTests
end OAI.NumberTheory.Langlands.ArithmeticIntersections
