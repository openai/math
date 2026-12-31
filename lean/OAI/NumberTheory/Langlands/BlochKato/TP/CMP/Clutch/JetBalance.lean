module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Jet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rapid
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Balancing compactly supported jets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open Cello Studio Real Filter
open scoped ContDiff Topology

lemma jet_cone {k : ℕ} {f : ℝ → ℝ} {M L : ℝ} (j : Jet k M f)
    (s : ∀ x, f x ≠ 0 → |x| ≤ L) :
    JetBound (cone 4) k f (exp (4*L) * M) := by
  refine ⟨j.smooth, ?_⟩
  intro n hn x
  rcases le_or_gt |x| L with h|h
  · rw [Real.norm_eq_abs, cone]
    exact mul_le_mul (exp_le_exp.mpr (by gcongr)) (j.bound _ hn x)
      (abs_nonneg _) (exp_pos _).le
  · have e : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_id.abs).mem_nhds h] with y hy
      by_contra ne
      exact not_le_of_gt hy (s y ne)
    have := j.nonneg
    rw [e.iteratedDeriv_eq, iteratedDeriv_const, ite_self, norm_zero, mul_zero]
    positivity

lemma jet_mul_box (k : ℕ) (L : ℝ) {g : ℝ → ℝ} (g' : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {f : ℝ → ℝ}, Jet k M f →
      (∀ x, f x ≠ 0 → |x| ≤ L) →
      Jet k (C*M) (fun x => g x * f x) := by
  let mul (x : ℝ) := g x * smoothTransition (L+1+x) * smoothTransition (L+1-x)
  have s : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hm : ContDiff ℝ ∞ mul := (g'.mul (s.comp (by fun_prop))).mul (s.comp (by fun_prop))
  obtain ⟨D,hD,j⟩ := Jet.exists_tail k hm
    (show ∀ x < -(L+1), mul x = 0 from fun x hx => by
      simp [mul, smoothTransition.zero_of_nonpos (show L+1+x ≤ 0 by linarith)])
    (show ∀ x, L+1 < x → mul x = 0 from fun x hx => by
      simp [mul, smoothTransition.zero_of_nonpos (show L+1-x ≤ 0 by linarith)])
  refine ⟨2^k*D, by positivity, fun {M f} hf box => (j.mul hf).congr ?_⟩
  intro x
  by_cases e : f x = 0
  · simp [e]
  obtain ⟨a,b⟩ := abs_le.mp (box x e)
  simp [mul, smoothTransition.one_of_one_le (show 1 ≤ L+1+x by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ L+1-x by linarith)]

lemma jet_balance (k : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} {f : ℝ → ℝ}, Jet k M f →
      (∀ x, f x ≠ 0 → |x| ≤ L) →
      JetBound (cone 4) k (fun x => exp (x/2) * f x) (C*M) := by
  obtain ⟨C,hC,j⟩ := jet_mul_box k L (g := fun x => exp (x/2)) (by fun_prop)
  refine ⟨exp (4*L) * C, by positivity, ?_⟩
  intro M f h s
  rw [mul_assoc]
  exact jet_cone (j h s) fun x hx => s x (right_ne_zero_of_mul hx)

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
