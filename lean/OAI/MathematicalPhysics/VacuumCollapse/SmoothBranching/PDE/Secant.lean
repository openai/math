module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Factoring differences

A finite-dimensional Hadamard lemma (`exists_secant`): write the difference
`f x - f y` exactly as `S (x, y) (x - y)` on compacta, where `S` is a smooth family
of linear maps. Useful for proving stability estimates directly by composition
and product estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

universe u v

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem integral_contDiff_aux {G : Type (max u v)} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : ℕ} {f : E × ℝ → G} (hf : ContDiff ℝ n f) (a b : ℝ) :
    ContDiff ℝ n (fun x => ∫ t in a..b, f (x, t)) := by
  induction n generalizing G with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f (x, t)) hf.continuous a b
  | succ n ih =>
    rw [Nat.cast_succ] at *
    let g (p : E × ℝ) := fderiv ℝ (fun y => f (y, p.2)) p.1
    have hg : ContDiff ℝ n g := by
      refine ContDiff.fderiv (f := fun p : E × ℝ => fun y => f (y, p.2)) ?_ contDiff_fst le_rfl
      exact hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    rw [contDiff_succ_iff_hasFDerivAt]
    refine ⟨_, ih hg, fun x => ?_⟩
    have hfc (y) : Continuous (fun t => f (y, t)) :=
      hf.continuous.comp (continuous_const.prodMk continuous_id)
    have hgc : Continuous (fun t => g (x, t)) :=
      hg.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc : IsCompact (uIcc a b)))
      |>.exists_bound_of_continuousOn hg.continuous.continuousOn
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun y t => g (y, t)) (bound := fun _ => C)
      (Metric.closedBall_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y => (hfc y).aestronglyMeasurable)
      ((hfc x).intervalIntegrable a b)
      hgc.aestronglyMeasurable
      (Eventually.of_forall fun t ht y hy => hC (y, t) ⟨hy, uIoc_subset_uIcc ht⟩)
      (continuous_const.intervalIntegrable _ _) ?_
    exact Eventually.of_forall fun _ _ _ _ => ((hf.differentiable (by simp)).comp
      (differentiable_id.prodMk (differentiable_const _)) _).hasFDerivAt

variable {f : E → F} {K U : Set E}

/-- Cut off extending a map from a neighborhood of a closed set. -/
public theorem exists_global_contDiff {n : ℕ∞ω} (hn : n ≤ ∞) (hK : IsClosed K)
    (hU : IsOpen U) (hs : K ⊆ U) (hf : ContDiffOn ℝ n f U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ E) (n := ⊤) hU.isClosed_compl hK
    (disjoint_compl_left.mono_right hs)
  have hχ : ContDiff ℝ n χ :=
    (contMDiff_iff_contDiff.mp χ.contMDiff).of_le hn
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(nhds_le_nhdsSet (show x ∈ Uᶜ from hx)) h0] with y hy
      simp only [hy, zero_smul]
  · filter_upwards [(nhds_le_nhdsSet hx) h1] with y hy
    simp only [hy, one_smul]

variable [CompleteSpace F]

private theorem global_secant {n : ℕ∞} (hf : ContDiff ℝ ((n : ℕ∞ω) + 1) f) :
    ∃ S : E × E → E →L[ℝ] F, ContDiff ℝ n S ∧
      (∀ x y, f x - f y = S (x, y) (x - y)) ∧
      (∀ x, S (x, x) = fderiv ℝ f x) := by
  let G (p : (E × E) × ℝ) := fderiv ℝ f (p.1.2 + p.2 • (p.1.1 - p.1.2))
  have hG : ContDiff ℝ n G := (hf.fderiv_right le_rfl).comp
    ((contDiff_snd.comp contDiff_fst).add
      (contDiff_snd.smul
        ((contDiff_fst.comp contDiff_fst).sub (contDiff_snd.comp contDiff_fst))))
  refine ⟨fun p => ∫ t in (0 : ℝ)..1, G (p, t), ?_, fun x y => ?_, fun x => ?_⟩
  · generalize n = n' at hG ⊢
    induction n' with
    | top =>
      exact contDiff_infty.mpr fun m => integral_contDiff_aux (contDiff_infty.mp hG m) _ _
    | coe m =>
      exact integral_contDiff_aux hG _ _
  · have hc : Continuous (fun t => G ((x, y), t)) :=
      hG.continuous.comp (continuous_const.prodMk continuous_id)
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (G ((x, y), t) (x - y)) t := by
      refine (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ?_
      simpa using (((hasDerivAt_id' t).smul_const (x - y)).const_add y)
    rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
    simp
  · simp [G]

public theorem exists_secant_on {n : ℕ∞} (hK : IsClosed K) (hU : IsOpen U)
    (hs : K ⊆ U) (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f U) :
    ∃ S : E × E → E →L[ℝ] F, ContDiff ℝ n S ∧
      (∀ x ∈ K, ∀ y ∈ K, f x - f y = S (x, y) (x - y)) ∧
      (∀ x ∈ K, S (x, x) = fderiv ℝ f x) := by
  have hn : (n : ℕ∞ω) + 1 ≤ ∞ := WithTop.coe_le_coe.mpr (show n + 1 ≤ ⊤ from le_top)
  obtain ⟨g, hg, he⟩ := exists_global_contDiff hn hK hU hs hf
  obtain ⟨S, hS, hs, hd⟩ := global_secant hg
  refine ⟨S, hS, fun x hx y hy => ?_, fun x hx => (hd x).trans (he x hx).fderiv_eq⟩
  rw [← (he x hx).self_of_nhds, ← (he y hy).self_of_nhds, hs]

public theorem exists_smooth_secant (hK : IsCompact K) (hU : IsOpen U)
    (hs : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ S : E × E → E →L[ℝ] F, ContDiff ℝ ∞ S ∧
      (∀ x ∈ K, ∀ y ∈ K, f x - f y = S (x, y) (x - y)) ∧
      (∀ x ∈ K, S (x, x) = fderiv ℝ f x) :=
  exists_secant_on hK.isClosed hU hs hf

/-- Smoothly factor differences on compacta (finite-regularity version). -/
public theorem exists_secant (n : ℕ) (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ((n : ℕ∞ω) + 1) f x) :
    ∃ S : E × E → E →L[ℝ] F, ContDiff ℝ n S ∧
      (∀ x ∈ K, ∀ y ∈ K, f x - f y = S (x, y) (x - y)) ∧
      (∀ x ∈ K, S (x, x) = fderiv ℝ f x) := by
  let U := {x | ContDiffAt ℝ ((n : ℕ∞ω) + 1) f x}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hx =>
    ContDiffAt.eventually hx (by simp)
  exact exists_secant_on (n := (n : ℕ∞)) hK.isClosed hU (fun _ hx => hf _ hx)
    (fun _ hx => ContDiffAt.contDiffWithinAt hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
