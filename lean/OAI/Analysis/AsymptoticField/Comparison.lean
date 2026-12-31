module

public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.MVT
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Scalar comparison on Colombeau intervals

Variant permitting only forward action exponential to be defined.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set

variable [Scale] {a b : 𝓡} {f g : 𝓡 → 𝓡}

private lemma weighted (hab : a ≤ b) (hf : NearlyInternalOn f (Icc a b))
    (hg : NearlyInternalOn g (Icc a b)) {C : 𝓡} (he : ∀ x ∈ Icc a b, ExpOK (C - g x))
    (h : ∀ x ∈ Ioo a b, ∃ f' g', HasDerivAt f f' x ∧ HasDerivAt g g' x ∧ f' ≤ g' * f x) :
    cexp (C - g b) * f b ≤ cexp (C - g a) * f a := by
  apply ((((NearlyInternalOn.const C).sub hg).cexp he).mul hf).le_of_deriv_nonpos hab
  intro x hx
  obtain ⟨F, G, hF, hG, hd⟩ := h x hx
  refine ⟨_, ((hasDerivAt_cexp (he x (Ioo_subset_Icc_self hx))).comp_of_eq x
    (hG.const_sub C) rfl).fun_mul hF, ?_⟩
  dsimp
  convert mul_nonpos_of_nonneg_of_nonpos (cexp_nonneg (C - g x)) (sub_nonpos.mpr hd) using 1
  ring

/-- Gronwall via an integrating factor anchored at b: we need only exponentials of
forward increments, and no reciprocal (the factor may be zero). -/
lemma NearlyInternalOn.exp_compare (hab : a ≤ b) (hf : NearlyInternalOn f (Icc a b))
    (hg : NearlyInternalOn g (Icc a b)) (he : ∀ x ∈ Icc a b, ExpOK (g b - g x))
    (h : ∀ x ∈ Ioo a b, ∃ f' g', HasDerivAt f f' x ∧ HasDerivAt g g' x ∧ f' ≤ g' * f x) :
    f b ≤ AsymptoticField.cexp (g b - g a) * f a := by
  simpa using weighted hab hf hg he h

private lemma weighted_ge (hab : a ≤ b) (hf : NearlyInternalOn f (Icc a b))
    (hg : NearlyInternalOn g (Icc a b)) {C : 𝓡} (he : ∀ x ∈ Icc a b, ExpOK (C - g x))
    (h : ∀ x ∈ Ioo a b, ∃ f' g', HasDerivAt f f' x ∧ HasDerivAt g g' x ∧ g' * f x ≤ f') :
    cexp (C - g a) * f a ≤ cexp (C - g b) * f b := by
  have h' := weighted hab hf.neg hg he (by
    intro x hx
    obtain ⟨F, G, hF, hG, hd⟩ := h x hx
    exact ⟨_, _, hF.neg, hG, by rw [mul_neg G, neg_le_neg_iff]; exact hd⟩)
  rwa [mul_neg (cexp _), mul_neg (cexp _), neg_le_neg_iff] at h'

/-- Lower bound by the same integrating factor argument. -/
lemma NearlyInternalOn.exp_compare_ge (hab : a ≤ b) (hf : NearlyInternalOn f (Icc a b))
    (hg : NearlyInternalOn g (Icc a b)) (he : ∀ x ∈ Icc a b, ExpOK (g b - g x))
    (h : ∀ x ∈ Ioo a b, ∃ f' g', HasDerivAt f f' x ∧ HasDerivAt g g' x ∧ g' * f x ≤ f') :
    AsymptoticField.cexp (g b - g a) * f a ≤ f b := by
  simpa using weighted_ge hab hf hg he h

/-- With an absolute derivative bound, we can also estimate from the terminal value. -/
lemma NearlyInternalOn.exp_compare_both (hab : a ≤ b) (hf : NearlyInternalOn f (Icc a b))
    (hg : NearlyInternalOn g (Icc a b))
    (he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ExpOK (g y - g x))
    (h : ∀ x ∈ Ioo a b, ∃ f' g', HasDerivAt f f' x ∧ HasDerivAt g g' x ∧ |f'| ≤ g' * f x) :
    f b ≤ AsymptoticField.cexp (g b - g a) * f a ∧ f a ≤ AsymptoticField.cexp (g b - g a) * f b := by
  constructor
  · apply exp_compare hab hf hg (fun x hx => he x hx b (right_mem_Icc.mpr hab) hx.2)
    intro x hx
    obtain ⟨_, _, hF, hG, hd⟩ := h x hx
    exact ⟨_, _, hF, hG, (le_abs_self _).trans hd⟩
  · -- Reverse: replace g by -g and anchor at a; the action is still forward.
    have ht := weighted_ge (C := -g a) hab hf hg.neg
      (by
        intro x hx
        rw [neg_sub_neg]
        exact he a (left_mem_Icc.mpr hab) x hx hx.1)
      (by
        intro x hx
        obtain ⟨_, G, hF, hG, hd⟩ := h x hx
        exact ⟨_, _, hF, hG.neg, by rw [neg_mul G]; exact (abs_le.mp hd).1⟩)
    rwa [sub_self, cexp_zero, one_mul, neg_sub_neg] at ht

end AsymptoticField

end

end OAI.Analysis
