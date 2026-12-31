module

public import OAI.LieTheory.Langlands.FiniteDM
public import OAI.NumberTheory.Langlands.HilbRep.Vector

import Mathlib.Analysis.Calculus.Deriv.Comp
import OAI.LieTheory.Langlands.Itr
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Vector form of finite-order factorization
-/

public section

noncomputable section

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

universe u v

open _root_.MeasureTheory Topology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsMatrixLie G]

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
  {f : G → E}

omit [IsMatrixLie G] in
private lemma leftDeriv_comp_clm (hf : Smooth f) (X : LieAlg G) :
    leftDeriv X (T ∘ f) = T ∘ leftDeriv X f := by
  funext g
  refine (((hf.clm T).isCAt g).hasDerivAt (by simp) X).unique ?_
  exact T.hasFDerivAt.comp_hasDerivAt _ ((hf.isCAt g).hasDerivAt (by simp) X)

lemma leftItr_comp_clm (hf : Smooth f) (xs : List (LieAlg G)) :
    leftItr xs (T ∘ f) = T ∘ leftItr xs f := by
  induction xs with
  | nil => rfl
  | cons X xs ih =>
    rw [leftItr_cons, leftItr_cons, ih, leftDeriv_comp_clm T (hf.smooth_leftItr _)]

end

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma vector_of_scalar_expansion [IsFiniteMeasureOnCompacts μ] {r : ℕ}
    {k : Fin r → G → ℂ} {xs : Fin r → List (LieAlg G)}
    (hc : ∀ i, Continuous (k i)) (hs : ∀ i, HasCompactSupport (k i))
    (he : ∀ f : G → ℂ, Smooth f →
      f 1 = ∑ i, ∫ g, k i g * leftItr (xs i) f g ∂μ)
    (f : G → E) (hf : Smooth f) :
    f 1 = ∑ i, ∫ g, k i g • leftItr (xs i) f g ∂μ := by
  by_contra h
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨T, -, hT⟩ := exists_dual_vector ℂ _ hn
  apply (show (↑_ : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hn)
  refine hT.symm.trans ?_
  rw [map_sub, map_sum, sub_eq_zero]
  let L := T.restrictScalars ℝ
  refine (he (L ∘ f) (hf.clm L)).trans (Finset.sum_congr rfl fun i _ => ?_)
  have hi : Integrable (fun g => k i g • leftItr (xs i) f g) μ :=
    ((hc i).smul (hf.smooth_leftItr _).continuous).integrable_of_hasCompactSupport
      ((hs i).smul_right (f' := leftItr (xs i) f))
  rw [leftItr_comp_clm L hf, ← T.integral_comp_comm hi]
  simp only [map_smul, smul_eq_mul]
  rfl

variable [μ.IsHaarMeasure] [FiniteDM.{u}]

/-- Vector-valued version of `FiniteDM.expand`. -/
lemma FiniteDM.expand_vector (m : ℕ) {s : Set G} (hs : s ∈ 𝓝 1) :
    ∃ (r : ℕ) (k : Fin r → G → ℂ) (xs : Fin r → List (LieAlg G)),
      (∀ i, IsC m (k i) ∧ HasCompactSupport (k i) ∧ tsupport (k i) ⊆ s) ∧
      ∀ f : G → E, Smooth f →
        f 1 = ∑ i, ∫ g, k i g • leftItr (xs i) f g ∂μ := by
  obtain ⟨r, k, xs, hk, e⟩ := FiniteDM.expand μ m hs
  exact ⟨r, k, xs, hk, vector_of_scalar_expansion μ
    (fun i => (hk i).1.continuous) (fun i => (hk i).2.1) e⟩

/-- Every smooth vector is a finite sum of convolutions by arbitrarily
regular kernels. -/
lemma FiniteDM.expand_smooth (π : HilbRep G) (m : ℕ)
    {s : Set G} (hs : s ∈ 𝓝 1) :
    ∃ (r : ℕ) (k : Fin r → G → ℂ) (xs : Fin r → List (LieAlg G)),
      (∀ i, IsC m (k i) ∧ HasCompactSupport (k i) ∧ tsupport (k i) ⊆ s) ∧
      ∀ v : π.Smooth, v.val = ∑ i, ∫ g, k i g • π.ρ g (π.dρs (xs i) v) ∂μ := by
  obtain ⟨r, k, xs, hk, e⟩ := FiniteDM.expand_vector (E := π) μ m hs
  refine ⟨r, k, xs, hk, fun v => ?_⟩
  have d (l : List (LieAlg G)) :
      leftItr l (fun g => π.ρ g v) = fun g => π.ρ g (π.dρs l v) := by
    induction l with
    | nil => rfl
    | cons X l ih => rw [leftItr_cons, ih, π.dρs_cons, π.orbit_dρ]
  simpa only [d, map_one] using! e (fun g => π.ρ g v) v.property

end OAI.LieTheory.Langlands
