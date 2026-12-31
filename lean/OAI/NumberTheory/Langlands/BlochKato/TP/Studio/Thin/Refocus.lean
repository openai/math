module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Masks.Notch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pick
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidLimit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidOp

/-!
# Refocusing while retaining frequency samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Analysis.Langlands

open Real (exp)
open scoped ContDiff

open Masks Filter

variable {X : Set ℝ} {B : ℝ}

/-- Match any rapidly decaying signal by one more rapidly decaying,
at all requested frequencies, with tame seminorm estimates. -/
theorem Thin.refocus (h : Thin X) (simple : Simple) (hB : 1 ≤ B) :
    ∃ k : ℕ, ∃ c : ℕ → ℝ, (∀ j, 0 ≤ c j) ∧
      ∀ f : ℝ → ℝ, Rapid (cone (1/4)) f → ∃ g : ℝ → ℝ,
        (∀ t ∈ X, pick g t = pick f t) ∧
        (∀ j, JetBound (cone B) j g (c j * rapidSize (cone (1/4)) (j+k) f)) := by
  let Y := X ∪ {x | -x ∈ X}
  have hy : Thin Y := h.union h.reflect
  obtain ⟨S, hs, all⟩ := hy.exhaust
  obtain ⟨k, M, hM, mk⟩ := masks simple hy hB
  let c := fee B M
  refine ⟨4+k, c, fee_nonneg B hM, fun f hf => ?_⟩
  let d j := c j * rapidSize (cone (1/4)) (j+(4+k)) f
  have finite (n : ℕ) : ∃ F : ℝ → ℂ, (∀ t ∈ S n, angFT F t = pick f t) ∧
      ∀ j, JetBound (cone B) j F (d j) := by
    obtain ⟨m, mask, zeros⟩ := mk _ (hs n)
    obtain ⟨F, bd, eq⟩ := mask.localize hf.complex
    refine ⟨F, fun t ht => ?_, fun j => bd j _ (hf.bound _).complex⟩
    exact eq (Complex.I*t) (by simp) (by simpa [vert] using zeros t ht)
  choose F eq bd using finite
  have pos : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨g, bg, φ, hφ, lim⟩ := JetBound.subseq
    (fun x => mul_nonneg pos.le (abs_nonneg x)) (fun j n => bd n j)
  have rg : Rapid (cone B) g := fun j => ⟨_, bg j⟩
  have sample (t) (ht : t ∈ Y) : angFT g t = pick f t := by
    obtain ⟨n, hn⟩ := all t ht
    exact tendsto_nhds_unique (rapid_ang_limit pos (fun k => bd (φ k) 0) lim t)
      (tendsto_const_nhds.congr'
        ((hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).mono
          (fun k hk => (eq (φ k) t (hn _ hk)).symm)))
  refine ⟨_, fun t ht => ?_, fun j => (bg j).re⟩
  exact pick_real (rg.L1 pos) f t (sample _ (.inl ht)) (sample _ (.inr (by simpa)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
