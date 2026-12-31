module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidJet
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Linear operations on rapid jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {C : ℝ}
  {w v : ℝ → ℝ} {j : ℕ}

theorem JetBound.linear (h : JetBound w j f C) (L : E →L[ℝ] F)
    {D : ℝ} (hn : 0 ≤ D) (hb : ∀ x, ‖L x‖ ≤ D * ‖x‖) :
    JetBound w j (L ∘ f) (D*C) := by
  let g k := L ∘ iteratedDeriv k f
  have hg : ChainJet g :=
    fun k x => L.hasFDerivAt.comp_hasDerivAt x (chainJet_iteratedDeriv h.smooth k x)
  have e : g 0 = L ∘ f := by simp [g]
  rw [← e]
  apply hg.bound
  intro k hk x
  refine le_trans (mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.est hk x) hn

theorem Rapid.linear (h : Rapid w f) (L : E →L[ℝ] F) : Rapid w (L ∘ f) :=
  fun j => ⟨_, (h.bound j).linear L (norm_nonneg _) L.le_opNorm⟩

theorem JetBound.contract (h : JetBound w j f C) (L : E →L[ℝ] F)
    (hb : ∀ x, ‖L x‖ ≤ ‖x‖) : JetBound w j (L ∘ f) C :=
  (h.linear L zero_le_one (fun x => by rw [one_mul]; exact hb x)).weaken (one_mul _).le

theorem JetBound.complex {f : ℝ → ℝ} (h : JetBound w j f C) :
    JetBound w j (fun x => (f x : ℂ)) C :=
  h.contract Complex.ofRealCLM (fun _ => (Complex.norm_real _).le)

theorem JetBound.re {f : ℝ → ℂ} (h : JetBound w j f C) :
    JetBound w j (fun x => (f x).re) C :=
  h.contract Complex.reCLM Complex.abs_re_le_norm

theorem Rapid.complex {f : ℝ → ℝ} (h : Rapid w f) : Rapid w (fun x => (f x : ℂ)) :=
  h.linear Complex.ofRealCLM

theorem Rapid.re {f : ℝ → ℂ} (h : Rapid w f) : Rapid w (fun x => (f x).re) :=
  h.linear Complex.reCLM

theorem Rapid.const_mul {f : ℝ → ℂ} (h : Rapid w f) (c : ℂ) : Rapid w (fun x => c * f x) :=
  h.linear (ContinuousLinearMap.mul ℝ ℂ c)

theorem JetBound.either (h : JetBound w j f C) (g : JetBound v j f C)
    {u : ℝ → ℝ} (e : ∀ x, u x = w x ∨ u x = v x) :
    JetBound u j f C := by
  refine ⟨h.smooth, fun hk x => ?_⟩
  rcases e x with hx | hx
  · rw [hx]; exact h.est hk x
  · rw [hx]; exact g.est hk x

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
