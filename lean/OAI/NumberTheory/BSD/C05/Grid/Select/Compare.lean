module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Loeb.Core
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Comparison in mean on limit law spaces
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
open scoped Matrix
namespace OAI.NumberTheory.BSD.C05.Select


/-- Expected value in lanes ≤ expected value in steps. -/
structure Compare (P : Bool → OpenProb) (f : ∀ b, (P b).Ω → ℝ) : Prop where
  integrable b : Integrable (f b) (P b).μ
  le : ∫ x, f false x ∂(P false).μ ≤ ∫ x, f true x ∂(P true).μ

namespace Compare

variable {P : Bool → OpenProb} {f g : ∀ b, (P b).Ω → ℝ}

lemma congr (h : Compare P f) (he : ∀ b x, f b x = g b x) : Compare P g := by
  have : f = g := funext fun _ => funext (he _)
  rwa [← this]

lemma add (hf : Compare P f) (hg : Compare P g) :
    Compare P (fun b x => f b x + g b x) where
  integrable _ := (hf.integrable _).add (hg.integrable _)
  le := by
    rw [integral_add (hf.integrable _) (hg.integrable _),
      integral_add (hf.integrable _) (hg.integrable _)]
    exact add_le_add hf.le hg.le

lemma const (c : ℝ) : Compare P (fun _ _ => c) where
  integrable _ := integrable_const _
  le := by simp

lemma div (h : Compare P f) {c : ℝ} (hc : 0 ≤ c) :
    Compare P (fun b x => f b x / c) where
  integrable _ := (h.integrable _).div_const _
  le := by
    rw [integral_div, integral_div]
    exact div_le_div_of_nonneg_right h.le hc

lemma dct {F : ℕ → ∀ b, (P b).Ω → ℝ}
    (hf : ∀ n, Compare P (F n))
    (hb : ∀ b, ∃ g, Integrable g (P b).μ ∧ ∀ x n, |F n b x| ≤ g x)
    (ht : ∀ b x, Tendsto (fun n => F n b x) atTop (𝓝 (f b x))) :
    Compare P f := by
  have hm b n := ((hf n).integrable b).aestronglyMeasurable
  have hl b := Filter.Eventually.of_forall (f := ae (P b).μ) (ht b)
  choose g hg hub using hb
  have ht' b := tendsto_integral_of_dominated_convergence (g b) (hm b) (hg b)
    (fun n => .of_forall fun x => hub b x n) (hl b)
  refine ⟨fun b => ?_, le_of_tendsto_of_tendsto' (ht' false) (ht' true) fun n => (hf n).le⟩
  exact (hg b).mono' (aestronglyMeasurable_of_tendsto_ae atTop (hm b) (hl b))
    (.of_forall fun x => le_of_tendsto' (ht b x).norm (hub b x))

end Compare
end OAI.NumberTheory.BSD.C05.Select
