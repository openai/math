module

public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.VectorCalculus.PartialDerivatives
public import OAI.Analysis.Calculus.JointSpatial.DifferentiationUnderIntegral

/-! # Differentiating under the integral via coordinate derivative bounds -/

open OAI.Analysis.Calculus.JointSpatial
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff

namespace VectorCalculus

open scoped FastVector

variable {E A : Type*} [MeasurableSpace A] {μ : Measure A} [NormedAddCommGroup E]

variable {d : ℕ} [NormedSpace ℝ E]

namespace SmoothIntegrand

variable {k : ℕ∞ω} {f : A → V d → E} {S : Set (V d)} {x : V d}

theorem of_iteratedPartialDeriv (hk : k ≤ ∞) (hS : IsOpen S)
    (hs : ∀ᵐ a ∂μ, ∀ x ∈ S, ContDiffAt ℝ k (f a) x)
    (hb : ∀ is : List (Fin d), is.length ≤ k →
      DominatedOn (fun a => iteratedPartialDeriv is (f a)) μ S) :
    SmoothIntegrand k f μ S := by
  refine ⟨hk, hS, hs, fun j hj => ?_⟩
  have h := DominatedOn.sum Finset.univ fun idx _ =>
    (hb (List.ofFn (n := j) idx) (by simpa)).comp_clm (coordTensor idx)
  exact h.ae_congr
    (hs.mono fun a ha x hx => sum_coordTensor_iteratedPartialDeriv ((ha x hx).of_le hj))

theorem dom_iteratedPartialDeriv (hf : SmoothIntegrand k f μ S)
    (is : List (Fin d)) (hi : is.length ≤ k) :
    DominatedOn (fun a => iteratedPartialDeriv is (f a)) μ S := by
  refine ((hf.dom _ hi).comp_clm (ContinuousMultilinearMap.apply ℝ _ E
    (fun j => unitVec (is.get j)))).ae_congr ?_
  exact hf.smooth.mono fun _ h x hx => (iteratedPartialDeriv_eq_iteratedFDeriv is
    ((h x hx).of_le hi)).symm

theorem iteratedPartialDeriv_integral (hf : SmoothIntegrand k f μ S) (hx : x ∈ S)
    (is : List (Fin d)) (hi : is.length ≤ k) :
    iteratedPartialDeriv is (fun y => ∫ a, f a y ∂μ) x = ∫ a, iteratedPartialDeriv is (f a) x ∂μ := by
  rw [iteratedPartialDeriv_eq_iteratedFDeriv is ((hf.contDiffAt hx).of_le hi), hf.iter_integral hx hi,
    ContinuousMultilinearMap.integral_apply (hf.iter_integrable hx hi)]
  exact integral_congr_ae (hf.smooth.mono fun _ h =>
    (iteratedPartialDeriv_eq_iteratedFDeriv is ((h x hx).of_le hi)).symm)

end SmoothIntegrand
end VectorCalculus

end

end OAI.Analysis
