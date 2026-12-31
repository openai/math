module

public import OAI.NumberTheory.Langlands.LocalCore
public import OAI.NumberTheory.Langlands.Length.ProfileDefs
import OAI.NumberTheory.Langlands.Length.H
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Depth bounds in local models
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C]

theorem Length.sb_tau_ker (ℓ : Length C ℝ) (X : C) (t : ℝ) :
    ℓ.sb (tau t X).ker = ℓ.h X t := by
  let := ℓ.balanced_of_tau
  rw [tau_ker, ℓ.sb_K]

variable [Measured C] [LocalCore C]

theorem integrable_evlen (X : C) : Integrable (fun e => evlen e X) (evalLaw C) :=
  (continuous_evlen X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bounded_evlen_h (X : C) :
    ∃ K, ∀ e t, (evlen e).h X t ≤ max t 0 * K := by
  obtain ⟨K,h⟩ := bounded_evlen X
  refine ⟨K, fun e t => ?_⟩
  rw [mul_comm, ← (evlen e).h_clamp, ← Length.sb_tau_ker]
  exact h _ _ (le_max_right ..)

instance (e : Eval C) : (evlen e).DepthBounded where
  toBalanced := (evlen e).balanced_of_tau
  bound X := by
    obtain ⟨K,h⟩ := bounded_evlen_h X
    exact ⟨K,h e⟩

instance (priority := low) : (len C).DepthBounded where
  toBalanced := (len C).balanced_of_tau
  bound X := by
    obtain ⟨K,h⟩ := bounded_evlen_h X
    refine ⟨K, fun t => ?_⟩
    unfold Length.h
    rw [← integral_evlen]
    calc
      _ ≤ ∫ _ : Eval C, max t 0 * K ∂(evalLaw C) :=
        integral_mono (integrable_evlen _) (integrable_const _) (fun e => h e t)
      _ = _ := by simp

end OAI.NumberTheory.Langlands
