module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Letter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params

/-!
# Pixel: blur defeats powers of Q

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel


open Scale Filter

lemma blur_space {x : HR} (hx : QP x) (k : ℕ) :
    |x| * uf.cls blur ≤ (Q.intReal ^ k)⁻¹ := by
  growth +allPairs unfold [q,blur] [hx,huge_N]

lemma blur_space' {x : ℕ → ℝ} (hx : QP' x) (k : ℕ) :
    ∀ᶠ n in uf.f, |x n| * blur n ≤ ((q n : ℝ)^k)⁻¹ := by
  have h := blur_space hx k
  unfold Q at h
  ultra [h] with n hn
  simpa using hn

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

