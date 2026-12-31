module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth parameter-dependent integrals

Differentiating arbitrarily many times under the integral, assuming local
integrable bounds through each finite order. For finite-dimensional parameter
space, measurability of derivatives is automatic.
-/

public section

noncomputable section

open scoped ContDiff
open MeasureTheory Filter Topology

namespace OAI.LieTheory.Langlands

variable {α : Type*} [MeasurableSpace α]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sufficient conditions for differentiation under the integral. -/
structure DominatedJets (μ : Measure α) (n : WithTop ℕ∞) (f : α → E → F) : Prop where
  contDiff : ∀ᵐ a ∂μ, ContDiff ℝ n (f a)
  measurable : ∀ x, AEStronglyMeasurable (fun a => f a x) μ
  bound (d : ℕ) (hd : d ≤ n) (x : E) :
    ∃ s ∈ 𝓝 x, ∃ b : α → ℝ, Integrable b μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ s, ∀ i ≤ d, ‖iteratedFDeriv ℝ i (f a) y‖ ≤ b a

variable {μ : Measure α} {n : WithTop ℕ∞} {f : α → E → F} {i : ℕ}

namespace DominatedJets

lemma integrable (h : DominatedJets μ n f) (x : E) :
    Integrable (fun a => f a x) μ := by
  obtain ⟨s, hs, b, hb, hle⟩ := h.bound 0 (by simp) x
  refine hb.mono' (h.measurable x) (hle.mono fun a ha => ?_)
  simpa using ha x (mem_of_mem_nhds hs) 0 le_rfl

variable [FiniteDimensional ℝ E]

lemma measurable_clm {u : α → E →L[ℝ] F}
    (h : ∀ x, AEStronglyMeasurable (fun a => u a x) μ) :
    AEStronglyMeasurable u μ := by
  let b := Module.finBasis ℝ E
  let R := fun j => ContinuousLinearMap.smulRightL ℝ E F
      (b.coord j).toContinuousLinearMap
  have he : u = fun a => ∑ j, R j (u a (b j)) := by
    funext a
    ext x
    rw [sum_apply]
    change u a x = ∑ j, (b.repr x) j • u a (b j)
    simp_rw [← map_smul, ← map_sum, b.sum_repr]
  rw [he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    (R j).continuous.comp_aestronglyMeasurable (h _)

lemma measurable_fderiv (hm : ∀ x, AEStronglyMeasurable (fun a => f a x) μ)
    (x : E) (hd : ∀ᵐ a ∂μ, DifferentiableAt ℝ (f a) x) :
    AEStronglyMeasurable (fun a => fderiv ℝ (f a) x) μ := by
  refine measurable_clm fun v => aestronglyMeasurable_of_tendsto_ae
    (atTop (α := ℝ)) (f := fun t a => t • (f a (x + t⁻¹ • v) - f a x))
    (fun t => ((hm _).sub (hm _)).const_smul t)
    (hd.mono fun a ha => ha.hasFDerivAt.lim v (c := id) ?_)
  exact tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id

lemma measurable_jet (h : DominatedJets μ n f) (hi : i ≤ n) (x : E) :
    AEStronglyMeasurable (fun a => iteratedFDeriv ℝ i (f a) x) μ := by
  induction i generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous
      |>.comp_aestronglyMeasurable (h.measurable x)
  | succ i ih =>
    have hlt : (i : WithTop ℕ∞) < n :=
      lt_of_lt_of_le (by exact_mod_cast i.lt_succ_self) hi
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ => E) F).symm.continuous
      |>.comp_aestronglyMeasurable (measurable_fderiv (ih hlt.le) x
        (h.contDiff.mono fun _ ha => ha.differentiable_iteratedFDeriv hlt x))

lemma integrable_jet (h : DominatedJets μ n f) (hi : i ≤ n) (x : E) :
    Integrable (fun a => iteratedFDeriv ℝ i (f a) x) μ := by
  obtain ⟨s, hs, b, hb, hle⟩ := h.bound i hi x
  exact hb.mono' (h.measurable_jet hi x)
    (hle.mono fun _ ha => ha x (mem_of_mem_nhds hs) i le_rfl)

private lemma deriv_jet (h : DominatedJets μ n f) (hi : (i.succ : ℕ) ≤ n) (x : E) :
    HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ i (f a) y ∂μ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ => E) F
        (∫ a, iteratedFDeriv ℝ (i + 1) (f a) x ∂μ)) x := by
  let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F
  let F' := fun y a => L (iteratedFDeriv ℝ (i + 1) (f a) y)
  have he : (∫ a, F' x a ∂μ) = L (∫ a, iteratedFDeriv ℝ (i + 1) (f a) x ∂μ) := by
    exact L.toContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := ℝ)
      (F := E →L[ℝ] (E [×i]→L[ℝ] F)) (fun a => iteratedFDeriv ℝ (i + 1) (f a) x)
  change HasFDerivAt _ (L _) x
  rw [← he]
  obtain ⟨s, hs, b, hb, hle⟩ := h.bound i.succ hi x
  have hlt : (i : WithTop ℕ∞) < n :=
    lt_of_lt_of_le (by exact_mod_cast i.lt_succ_self) hi
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F') hs
    (Eventually.of_forall (h.measurable_jet hlt.le)) (h.integrable_jet hlt.le x)
    (L.continuous.comp_aestronglyMeasurable (h.measurable_jet hi x)) ?_ hb ?_
  · simpa only [F', LinearIsometryEquiv.norm_map] using
      (hle.mono fun _ ha y hy => ha y hy i.succ le_rfl)
  · filter_upwards [h.contDiff] with a ha y hy
    simpa only [fderiv_iteratedFDeriv, Function.comp_apply] using
      (ha.differentiable_iteratedFDeriv hlt y).hasFDerivAt

lemma iteratedFDeriv_integral (h : DominatedJets μ n f) (hi : i ≤ n) (x : E) :
    iteratedFDeriv ℝ i (fun y => ∫ a, f a y ∂μ) x =
      ∫ a, iteratedFDeriv ℝ i (f a) x ∂μ := by
  induction i generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm
      (fun a => f a x)).symm
  | succ i ih =>
    have hi' : (i : WithTop ℕ∞) ≤ n :=
      le_trans (by exact_mod_cast i.le_succ) hi
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, funext (ih hi'),
      (h.deriv_jet hi x).fderiv, LinearIsometryEquiv.symm_apply_apply]

lemma contDiff_integral (h : DominatedJets μ n f) (hn : n ≠ ω) :
    ContDiff ℝ n (fun x => ∫ a, f a x ∂μ) := by
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp hn
  rw [contDiff_iff_continuous_differentiable]
  constructor
  · intro i hi
    have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
    simp_rw [h.iteratedFDeriv_integral hi']
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨s, hs, b, hb, hle⟩ := h.bound i hi' x
    refine continuousAt_of_dominated (Eventually.of_forall (h.measurable_jet hi')) ?_ hb
      (h.contDiff.mono fun _ ha => (ha.continuous_iteratedFDeriv hi').continuousAt)
    filter_upwards [hs] with y hy
    exact hle.mono fun _ ha => ha y hy i le_rfl
  · intro i hi
    have hi' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hi.le
    have hi'' : (i.succ : WithTop ℕ∞) ≤ n := by
      exact_mod_cast (Order.add_one_le_of_lt hi)
    simp_rw [h.iteratedFDeriv_integral hi']
    exact fun x => (h.deriv_jet hi'' x).differentiableAt

end DominatedJets

end OAI.LieTheory.Langlands
