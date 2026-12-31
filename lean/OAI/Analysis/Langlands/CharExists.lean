module

public import OAI.Analysis.Langlands.Char
import OAI.GroupTheory.Langlands.RealCharacter

/-! All continuous characters on the time line. -/

public section

namespace OAI.Analysis.Langlands

open GroupTheory.Langlands NumberTheory.Langlands

open Multiplicative

theorem surjective_timeExp : Function.Surjective timeExp := by
  intro χ
  obtain ⟨s, hs⟩ := real_character (fun x => χ (ofAdd x))
    (χ.continuous.comp continuous_id.ofAdd) (by simp) (fun _ _ => by simp)
  exact ⟨s, DFunLike.ext _ _ fun x => (hs x.toAdd).symm⟩

theorem exists_timeChar (χ : Multiplicative ℝ →ₜ* ℂ) (h : ∀ x, ‖χ x‖ = 1) :
    ∃ t, timeChar t = χ := by
  obtain ⟨s, rfl⟩ := surjective_timeExp χ
  have h0 : s.re = 0 := by
    simpa [timeExp_apply, Complex.norm_exp] using h (ofAdd 1)
  exact ⟨s.im, congrArg timeExp (by
    rw [mul_comm]
    simpa only [h0, Complex.ofReal_zero, zero_add] using Complex.re_add_im s)⟩

end OAI.Analysis.Langlands
