module

public import OAI.Analysis.HeatKernel.Kernel
public import OAI.Analysis.VectorCalculus.Solenoidal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Vector fields and integration

* The heat action on solenoidal Lᵖ data has zero classical divergence.
  This follows by enlarging the class of allowed test functions.
* Tools for integration and testing in Lᵖ.
  In particular the solenoidal condition is closed there and
  preserved by Bochner integrals.
-/

open OAI.Analysis.VectorCalculus

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

public noncomputable section

open Filter _root_.MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace HeatKernel
open RCLike (re)
open scoped FastNormed FastVector

section
variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {z : 𝕜}

/-! ## Noncompact tests -/

variable {u : V d → V d 𝕜}

private lemma cutoff_exists :
    ∃ ψ : V d → 𝕜, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ψ 0 = 1 := by
  let b : ContDiffBump (0 : V d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let L : ℝ →L[ℝ] 𝕜 := RCLike.ofRealCLM
  exact ⟨_, L.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left (map_zero L), by simp [L]; exact b.eventuallyEq_one.self_of_nhds⟩

private lemma weighted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] {u : V d → E} {ψ : V d → 𝕜} (hc : HasCompactSupport ψ)
    (hψ : Continuous ψ) (hu : Integrable u) :
    (∀ r : ℝ, Integrable (fun y => ψ (r • y) • u y)) ∧
    Continuous (fun r : ℝ => ∫ y, ψ (r • y) • u y) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hψ
  have hi (r : ℝ) : Integrable (fun y => ψ (r • y) • u y) :=
    hu.bdd_smul (φ := fun y => ψ (r • y)) M
      (hψ.comp ((continuous_const (y := r)).smul continuous_id)).aestronglyMeasurable
      (.of_forall fun _ => hM _)
  refine ⟨hi, continuous_of_dominated (fun r => (hi r).aestronglyMeasurable) ?_
    (hu.norm.const_mul M) (.of_forall fun y =>
      (hψ.comp (continuous_id.smul continuous_const)).smul continuous_const)⟩
  exact fun r => .of_forall fun y =>
    (norm_smul_le ..).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))

private lemma cutoff_cont {φ ψ : V d → 𝕜} (i : Fin d)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hv : Integrable (fun y => φ y • u y))
    (hg : Integrable (fun y => partialDeriv i φ y • u y)) :
    Continuous (fun r : ℝ => ∫ y, partialDeriv i (fun x => ψ (r • x) * φ x) y • u y) := by
  have form (r : ℝ) (y : V d) :
      partialDeriv i (fun x => ψ (r • x) * φ x) y • u y =
        r • partialDeriv i ψ (r • y) • φ y • u y +
        ψ (r • y) • partialDeriv i φ y • u y := by
    have h : ContDiff ℝ ∞ (fun x => ψ (r • x)) :=
      hψ.comp ((contDiff_const (c := r)).smul contDiff_id)
    rw [partialDeriv_mul i (h.differentiable (by simp) y) (hφ.differentiable (by simp) y),
      partialDeriv_comp_smul, add_smul, mul_smul, smul_assoc, mul_smul]
  have hψ' : Continuous (partialDeriv i ψ) := contDiff_zero.mp (contDiff_partialDeriv hψ i (by simp))
  obtain ⟨h₁, c₁⟩ := weighted (hasCompactSupport_partialDeriv hc i) hψ' hv
  obtain ⟨h₂, c₂⟩ := weighted hc hψ.continuous hg
  refine ((continuous_id.smul c₁).add c₂).congr ?_
  intro r
  simp_rw [form]
  rw [integral_add, integral_smul]
  · rfl
  · exact (h₁ r).smul r
  · exact h₂ r

/-- Testing with a noncompactly supported function. The assumptions justify cutting off
and removing the cutoff. We state it with partial derivatives rather than a dot product. -/
theorem Solenoidal.sum_of_integrable (hu : Solenoidal u) {φ : V d → 𝕜}
    (hφ : ContDiff ℝ ∞ φ)
    (hv : Integrable (fun y => φ y • u y))
    (hg : ∀ i, Integrable (fun y => partialDeriv i φ y • u y)) :
    ∑ i, (∫ y, partialDeriv i φ y • u y) i = 0 := by
  obtain ⟨ψ, hψ, hc, h1⟩ := cutoff_exists (d := d) (𝕜 := 𝕜)
  let f (r : ℝ) := ∑ i, (∫ y, partialDeriv i (fun x => ψ (r • x) * φ x) y • u y) i
  have cf : Continuous f :=
    continuous_finsetSum _ fun i _ => (EuclideanSpace.proj i).continuous.comp
      (cutoff_cont i hφ hψ hc hv (hg i))
  have hz (r : ℝ) (hr : r ≠ 0) : f r = 0 := by
    have h : ContDiff ℝ ∞ (fun x => ψ (r • x) * φ x) :=
      (hψ.comp ((contDiff_const (c := r)).smul contDiff_id)).mul hφ
    have hk : HasCompactSupport (fun x => ψ (r • x) * φ x) :=
      (hc.comp_homeomorph (Homeomorph.smulOfNeZero r hr)).mul_right
    exact (integral_dot_grad_eq_sum hu.loc (h.of_le (by simp)) hk).symm.trans (hu.eq _ h hk)
  have lim : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := cf.continuousWithinAt
  have he : f 0 = 0 := tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono hz)
  simpa only [f, zero_smul, h1, one_mul] using he

/-! ## Applying to heat -/

variable {p : ℝ≥0∞}

theorem Solenoidal.coordDivergence_heat (hu : Solenoidal u) (hz : 0 < re z) (hp : 1 ≤ p)
    (hf : MemLp u p volume) : coordDivergence (heat z u) = 0 := by
  funext x
  let φ (y : V d) := -gaussianKernel z (x - y)
  have hφ : ContDiff ℝ ∞ φ :=
    ((contDiff_gaussianKernel z).comp (contDiff_const.sub contDiff_id)).neg
  have hd (i) (y : V d) : partialDeriv i φ y = partialDeriv i (gaussianKernel z) (x - y) := by
    unfold φ
    rw [partialDeriv_neg, neg_eq_iff_eq_neg]
    simpa [sub_eq_add_neg, partialDeriv_comp_add_left] using
      partialDeriv_comp_smul i (fun t => gaussianKernel z (x + t)) (-1) y
  have eqn (i : Fin d) : partialDeriv i (heat z u) x = ∫ y, partialDeriv i φ y • u y := by
    rw [← integral_sub_left_eq_self (μ := volume) (x' := x)]
    simp_rw [hd, sub_sub_cancel]
    exact iteratedPartialDeriv_heat hz hp hf [i] x
  have hi (l : List (Fin d)) : Integrable
    (fun y => iteratedPartialDeriv l (gaussianKernel z) (x - y) • u y) := by
    simpa only [sub_sub_cancel] using (integrable_heat hz hp hf l x).comp_sub_left x
  simp only [coordDivergence, eqn, Pi.zero_apply]
  apply Solenoidal.sum_of_integrable hu hφ
  · simp_rw [φ, neg_smul]; exact (hi []).neg
  · intro i
    simp_rw [hd]; exact hi [i]

theorem Solenoidal.heat (hu : Solenoidal u) (hz : 0 < re z) (hp : 1 ≤ p)
    (hf : MemLp u p volume) : Solenoidal (heat z u) :=
  (solenoidal_iff_coordDivergence ((contDiff_heat hz hp hf).of_le
    (by simp))).mpr (Solenoidal.coordDivergence_heat hu hz hp hf)

end

/-! ## Evaluation of integrals in Lp; translations -/

open scoped FastLp
open KernelOperators (Space)

section

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}
variable [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section

variable [NormedSpace ℝ E] [CompleteSpace E]

variable {F : α → Lp E p ν} {f : α → β → E}

omit [CompleteSpace E] in
private theorem exists_indicator_map {s : Set β} (hs : MeasurableSet s) (hs' : ν s < ⊤) :
    ∃ L : Lp E p ν →L[ℝ] Lp E 1 ν, ∀ v, L v =ᵐ[ν] s.indicator v := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let B := ContinuousLinearMap.lsmul (E := E) ℝ ℝ
  have hw := memLp_indicator_const p.conjExponent hs (1 : ℝ) (.inr hs'.ne)
  refine ⟨B.holderL ν _ p 1 (hw.toLp _), fun v =>
    (B.coeFn_holder (hw.toLp _) v).trans ?_⟩
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx]
  change s.indicator (fun _ => (1 : ℝ)) x • v x = _
  by_cases h : x ∈ s <;> simp [h]

variable [SFinite μ] [SigmaFinite ν]

/-- Evaluate a Bochner integral in `Lp` using jointly measurable representatives. -/
theorem lp_integral_eval
    (hF : Integrable F μ)
    (hf : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν))
    (he : ∀ᵐ a ∂μ, F a =ᵐ[ν] f a) :
    (∫ a, F a ∂μ : Lp E p ν) =ᵐ[ν] fun x => ∫ a, f a x ∂μ := by
  let v := ∫ a, F a ∂μ
  let u x := ∫ a, f a x ∂μ
  suffices h : ∀ s : Set β, MeasurableSet s → ν s < ⊤ →
      IntegrableOn v s ν ∧ IntegrableOn u s ν ∧
      (∫ x in s, v x ∂ν) = ∫ x in s, u x ∂ν from
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s a b => (h s a b).1)
      (fun s a b => (h s a b).2.1) (fun s a b => (h s a b).2.2)
  intro s hs hs'
  obtain ⟨L, hL⟩ := exists_indicator_map (E := E) (p := p) hs hs'
  let g a := s.indicator (f a)
  have hg : ∀ᵐ a ∂μ, L (F a) =ᵐ[ν] g a :=
    he.mono fun _ h => (hL _).trans h.indicator
  have hi := L.integrable_comp hF
  have hi' : Integrable (Function.uncurry g) (μ.prod ν) := by
    have hm : AEStronglyMeasurable (Function.uncurry g) (μ.prod ν) :=
      hf.indicator (measurable_snd hs)
    exact (integrable_prod_iff hm).mpr
      ⟨hg.mono fun _ h => (L1.integrable_coeFn _).congr h,
        hi.norm.congr (hg.mono fun _ h =>
          (L1.norm_eq_integral_norm _).trans (integral_congr_ae (h.fun_comp norm)))⟩
  have hu : s.indicator u = fun x => ∫ a, g a x ∂μ := by
    funext x
    by_cases h : x ∈ s <;> simp [g, h, u]
  rw [← integrable_indicator_iff hs, ← integrable_indicator_iff hs,
    ← integral_indicator hs, ← integral_indicator hs, hu]
  refine ⟨(L1.integrable_coeFn _).congr (hL v), hi'.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi', ← integral_congr_ae (hL v),
    ← L1.integral_eq_integral, show L v = _ from (L.integral_comp_comm hF).symm,
    L1.integral_eq, ← L1.integralCLM.integral_comp_comm hi]
  simp_rw [← L1.integral_eq]
  exact integral_congr_ae (hg.mono fun _ h =>
    (L1.integral_eq_integral _).trans (integral_congr_ae h))

end

variable {d : ℕ} (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E]

theorem continuous_translateLp_apply (hp : p ≠ ⊤)
    (v : Space d p E) :
    Continuous (fun a => translateLp 𝕜 a v) :=
  (continuous_const (y := v)).compMeasurePreservingLp
    (ContinuousMap.curry (⟨_, continuous_snd.add continuous_fst⟩ :
      C(V d × V d, V d))).continuous (fun a => measurePreserving_add_right volume a) hp

end

/-! ## Passing Lp properties through limits and integrals -/

variable {Ω α E : Type} [MeasurableSpace Ω] [MeasurableSpace α]
variable {μ : Measure α} {ν : Measure Ω}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_submodule [CompleteSpace E] (S : Submodule ℝ E)
    (hc : IsClosed (S : Set E)) {f : α → E} (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, f x ∈ S) :
    (∫ x, f x ∂μ) ∈ S := by
  have test {x} : S.mkQL x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero S
  rw [← test, ← S.mkQL.integral_comp_comm hf]
  exact integral_eq_zero_of_ae (h.mono fun _ hx => test.mpr hx)

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [NormedSpace ℝ E] in
theorem lp_ae_closed :
    IsClosed {x : Lp E p μ × Lp E q μ | x.1 =ᵐ[μ] x.2} := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  rw [nhds_prod_eq] at hy
  exact tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp hy.fst).congr hx EventuallyEq.rfl)
    (tendstoInMeasure_of_tendsto_Lp hy.snd)

private def aeSubmodule : Submodule ℝ (Lp E p μ × Lp E q μ) where
  carrier := {x | x.1 =ᵐ[μ] x.2}
  zero_mem' := (Lp.coeFn_zero ..).trans (Lp.coeFn_zero ..).symm
  add_mem' {x y} (hx : x.1 =ᵐ[μ] x.2) (hy : y.1 =ᵐ[μ] y.2) :=
    (Lp.coeFn_add ..).trans ((EventuallyEq.add hx hy).trans (Lp.coeFn_add ..).symm)
  smul_mem' r x (hx : x.1 =ᵐ[μ] x.2) :=
    (Lp.coeFn_smul ..).trans ((EventuallyEq.const_smul hx r).trans (Lp.coeFn_smul ..).symm)

variable [CompleteSpace E]

theorem lp_integral_ae {f : Ω → Lp E p μ} {g : Ω → Lp E q μ}
    (hf : Integrable f ν) (hg : Integrable g ν)
    (h : ∀ᵐ x ∂ν, f x =ᵐ[μ] g x) :
    (∫ x, f x ∂ν : Lp E p μ) =ᵐ[μ] (∫ x, g x ∂ν : Lp E q μ) := by
  have hfg := hf.prodMk hg
  have both := integral_submodule aeSubmodule lp_ae_closed hfg h
  change (∫ x, (f x, g x) ∂ν).1 =ᵐ[μ] (∫ x, (f x, g x) ∂ν).2 at both
  rwa [fst_integral hfg, snd_integral hfg] at both

theorem lp_interval_ae {f : ℝ → Lp E p μ} {g : ℝ → Lp E q μ}
    {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ Ioo a b, f t =ᵐ[μ] g t) :
    (∫ t in a..b, f t : Lp E p μ) =ᵐ[μ] (∫ t in a..b, g t : Lp E q μ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf hg
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact lp_integral_ae hf hg ((ae_restrict_mem measurableSet_Ioo).mono h)

theorem cont_testing {ψ : α → ℝ} (hψ : MemLp ψ p.conjExponent μ) :
    Continuous (fun f : Lp E p μ => ∫ x, ψ x • f x ∂μ) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let B := ContinuousLinearMap.lsmul (E := E) ℝ ℝ
  apply (B.lpPairing μ p.conjExponent p (hψ.toLp ψ)).continuous.congr
  intro f
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp] with x hx
  rw [hx]
  rfl

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

theorem solenoidal_lp_closed : IsClosed {x : Space d p (V d 𝕜) | Solenoidal x} := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  refine solenoidal_of_tendsto_integral ((Lp.memLp y).locallyIntegrable Fact.out)
    (p := atTop) (f := fun n => x n) (.of_forall hx) ?_
  intro ψ hψ hc
  exact ((cont_testing (p := p) (hψ.continuous.memLp_of_hasCompactSupport hc)).tendsto y).comp hy

@[expose] def solSubmodule : Submodule 𝕜 (Space d p (V d 𝕜)) where
  carrier := {x | Solenoidal x}
  zero_mem' := Solenoidal.zero.congr (Lp.coeFn_zero ..).symm
  add_mem' hx hy := (Solenoidal.add hx hy).congr (Lp.coeFn_add ..).symm
  smul_mem' r _ hx := (Solenoidal.smul hx r).congr (Lp.coeFn_smul ..).symm

theorem solenoidal_integral {f : α → Space d p (V d 𝕜)} (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, Solenoidal (f x)) :
    Solenoidal (∫ x, f x ∂μ : Space d p (V d 𝕜)) :=
  integral_submodule (solSubmodule.restrictScalars ℝ) solenoidal_lp_closed hf h

theorem solenoidal_interval {f : ℝ → Space d p (V d 𝕜)} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ Ioo a b, Solenoidal (f t)) :
    Solenoidal (∫ t in a..b, f t : Space d p (V d 𝕜)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact solenoidal_integral hf ((ae_restrict_mem measurableSet_Ioo).mono h)

theorem mem_closedSpan_solenoidal (f : KernelOperators.Space d p (V d 𝕜)) :
    f ∈ (Submodule.span 𝕜 {x : KernelOperators.Space d p (V d 𝕜) | Solenoidal x}).topologicalClosure ↔
      Solenoidal f := by
  let S : Submodule 𝕜 (KernelOperators.Space d p (V d 𝕜)) := solSubmodule
  have h : (S : Set _) = {x : KernelOperators.Space d p (V d 𝕜) | Solenoidal x} := rfl
  rw [← h, Submodule.span_eq, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    h, solenoidal_lp_closed.closure_eq]
  rfl

end HeatKernel

end

end OAI.Analysis
