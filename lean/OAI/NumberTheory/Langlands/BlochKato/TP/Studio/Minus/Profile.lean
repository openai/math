module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Theorem
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Realize
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Factorization
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Reflect
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Mollify
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Shifts
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidOp
import OAI.Analysis.Langlands.FourierBasic

/-!
# Existence of a short signed spectral annihilator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Analysis.Langlands

open Complex _root_.MeasureTheory Set
open scoped ComplexOrder

private structure Candidate (f : ℝ → ℂ) : Prop where
  rapid (a δ) : 0 < δ → Rapid (tilt a δ) f
  lt (z) : laplace f z = annihilator z * laplace cloud z

private lemma candidate : ∃ f, Candidate f := by
  obtain ⟨F,h⟩ := multiplier (U := univ)
  have s {a δ} (hδ : 0 < δ) : Strips univ a δ := ⟨hδ,trivial,trivial,trivial⟩
  exact ⟨F cloud, fun a δ hd => (h (s hd) (cloud_rapid a δ)).1,
    fun z => (h (s one_pos) (cloud_rapid _ _)).2 rfl⟩

private lemma ltEven {f} (h : Candidate f) (z) : laplace f (-z) = laplace f z := by
  rw [h.lt, h.lt, annihilator_neg, ← laplace_comp_neg,
    (show (fun x => cloud (-x)) = cloud by funext x; exact cloud_neg x)]

private lemma even {f} (h : Candidate f) : (fun x => f (-x)) = f := by
  have r := h.rapid 0 _ one_pos
  refine Rapid.eq_of_lt (fun j => ⟨_,(r.bound j).reflect ?_⟩) r one_pos (fun z _ => ?_)
  · simp [tilt,cone]
  · rw [laplace_comp_neg,ltEven h]

private lemma right {f} (h : Candidate f) (x) : (f x).im = 0 ∧ (0.541 ≤ x → f x ≤ 0) := by
  obtain ⟨c, hc, sum⟩ := series
  have hs : HasSum (fun n => c n * (ray (x-delay n) : ℂ)) (f x) := by
    refine shifts ray_rapid (h.rapid _ _ (by norm_num)) (by norm_num)
      (m := fun z => productL (1/2+z)) (fun z hz => sum z (by linarith))
      (fun z hz => ?_) x
    rw [h.lt, expansion (by linarith), ray_lt (by linarith), mul_assoc]
  constructor
  · refine (hs.mapL imCLM).unique (hasSum_zero.congr_fun (fun n => ?_))
    change (c n * _).im = 0
    simp [show (c n).im = 0 from (hc n).2.symm]
  · intro hx
    refine hasSum_le (fun n => ?_) hs hasSum_zero
    refine mul_nonpos_of_nonneg_of_nonpos (hc n) ?_
    exact ⟨ray_sign (x := x-delay n) (by linarith [delay_nonpos n]), rfl⟩

theorem profile : Theorem := by
  obtain ⟨f,h⟩ := candidate
  have eq : (fun x => ((f x).re : ℂ)) = f := by
    funext x; exact Complex.ext rfl (right h x).1.symm
  have pos : 0 < laplace f (1/2) := by
    rw [h.lt]
    exact mul_pos annihilator_pos (by simpa using cloud_pos (1/2))
  refine ⟨fun x => (f x).re, ⟨?_, by rwa [eq], by rwa [eq,ltEven h], ?_⟩, ?_⟩
  · rw [show cone 4 = tilt 0 4 by funext; simp [tilt]]
    exact (h.rapid _ _ (by norm_num)).re
  · intro x hx
    have e : f |x| = f x := by
      rcases abs_cases x with e | e
      · rw [e.1]
      · rw [e.1]; exact congrFun (even h) x
    rw [← e]
    exact ((right h _).2 hx).1
  · intro t ht
    rw [eq, h.lt, annihilates ht, zero_mul]

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
