module

public import OAI.Analysis.Langlands.BasisDerivative
public import OAI.Analysis.Langlands.SchwartzConvergence
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Criterion for Schwartz families using partial derivatives
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter
open scoped SchwartzMap ContDiff

namespace OAI.Analysis.Langlands

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] {A ι : Type*} [TopologicalSpace A] [Fintype ι]

omit [FiniteDimensional ℝ E] in
private lemma sum_est {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : ι → F →L[ℝ] G) (g : ι → E → F) (hs : ∀ i, ContDiff ℝ ∞ (g i))
    {C : ι → ℝ} {n : ℕ} {w : ℝ} (hw : 0 ≤ w) (x : E)
    (hc : ∀ i, w * ‖iteratedFDeriv ℝ n (g i) x‖ ≤ C i) :
    w * ‖iteratedFDeriv ℝ n (fun y ↦ ∑ i, L i (g i y)) x‖ ≤ ∑ i, ‖L i‖ * C i := by
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [iteratedFDeriv_sum (f := fun i y ↦ L i (g i y)) (fun i _ ↦
    (L i).contDiff.comp ((hs i).of_le hn)), Finset.sum_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (mul_le_mul_of_nonneg_left ((L i).norm_iteratedFDeriv_comp_left
    (hs i).contDiffAt hn) hw).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)

/-- Criterion for a continuously parametrized family of Schwartz functions.
One checks ordinary (separate) continuity and locally uniform rapid decay
on a class of functions closed under differentiation along basis directions. -/
lemma schwartz_criterion (P : (A → E → F) → Prop) (b : Module.Basis ι ℝ E)
    (hx : ∀ f, P f → ∀ a, Continuous (f a))
    (ha : ∀ f, P f → ∀ x, Continuous fun a ↦ f a x)
    (hd : ∀ f, P f → ∀ i, ∃ g, P g ∧ ∀ a x, HasLineDerivAt ℝ (f a) (g a x) x (b i))
    (hb : ∀ f, P f → ∀ a (k : ℕ), ∃ C, ∀ᶠ a' in 𝓝 a, ∀ x, ‖x‖ ^ k * ‖f a' x‖ ≤ C) :
    ∀ f, P f → ∃ g : A → 𝓢(E, F), Continuous g ∧ ∀ a x, g a x = f a x := by
  let L (i : ι) := ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have hfd (f) (hf : P f) : (∀ a, Differentiable ℝ (f a)) ∧
      ∃ g : ι → A → E → F, (∀ i, P (g i)) ∧
      ∀ a, fderiv ℝ (f a) = fun x ↦ ∑ i, L i (g i a x) := by
    choose g hg hder using hd f hf
    have he (a x) : HasFDerivAt (f a) (∑ i, L i (g i a x)) x :=
      hasFDerivAt_of_basis b (g := fun i ↦ g i a)
        (fun i ↦ Eventually.of_forall (hder i a)) (fun i ↦ (hx _ (hg i) a).continuousAt)
    exact ⟨fun a x ↦ (he a x).differentiableAt, g, hg, fun a ↦ funext fun x ↦ (he a x).fderiv⟩
  have hs (f) (hf : P f) (a) : ContDiff ℝ ∞ (f a) := by
    rw [contDiff_infty]
    intro n
    induction n generalizing f with
    | zero => simpa using hx f hf a
    | succ n ih =>
      obtain ⟨h, g, hg, he⟩ := hfd f hf
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv, he]
      exact ⟨h a, by simp, ContDiff.sum fun i _ ↦ (L i).contDiff.comp (ih _ (hg i))⟩
  have hbound (f) (hf : P f) (a) (k n : ℕ) :
      ∃ C, ∀ᶠ a' in 𝓝 a, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f a') x‖ ≤ C := by
    induction n generalizing f with
    | zero => simpa using hb f hf a k
    | succ n ih =>
      obtain ⟨_, g, hg, he⟩ := hfd f hf
      choose C hC using fun i ↦ ih _ (hg i)
      refine ⟨∑ i, ‖L i‖ * C i, ?_⟩
      filter_upwards [eventually_all.mpr hC] with a' hc x
      rw [iteratedFDeriv_succ_eq_comp_right, he, Function.comp_apply, LinearIsometryEquiv.norm_map]
      exact sum_est L (fun i ↦ g i a') (fun i ↦ hs _ (hg i) a') (by positivity) x
        (fun i ↦ hc i x)
  intro f hf
  let g (a : A) : 𝓢(E, F) :=
    ⟨f a, hs f hf a, fun k n ↦ by
      obtain ⟨C, hC⟩ := hbound f hf a k n
      exact ⟨C, hC.self_of_nhds⟩⟩
  refine ⟨g, continuous_iff_continuousAt.mpr fun a ↦ ?_, fun _ _ ↦ rfl⟩
  refine tendsto_schwartz (fun k n ↦ ?_) (fun x ↦ (ha f hf x).tendsto a)
  obtain ⟨C, hC⟩ := hbound f hf a k n
  refine ⟨max 0 C, hC.mono fun a' h ↦ ?_⟩
  exact SchwartzMap.seminorm_le_bound _ _ _ _ (le_max_left ..)
    (fun x ↦ (h x).trans (le_max_right ..))

end OAI.Analysis.Langlands
