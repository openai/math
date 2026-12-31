module

public import OAI.NumberTheory.Langlands.TailTensorBasic
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.WinProfile
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.Integral

/-!
# Product with windows of a formal bundle scales lengths
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open Depths MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]

variable {Y : C} {d : ℝ}

theorem evlen_win_tensor (e : Eval C) (A : FB C) (hy : Killed d Y) :
    evlen e (win d A ⊗ₒ Y) = evlen e (win 1 A) * evlen e Y := by
  rw [← (evlen e).integral_profile_total (hy.tensor_left _),
    ← (evlen e).integral_profile_total hy, ← integral_const_mul]
  congr 1
  funext t
  rw [profile_tensor, Length.profile_win]
  split
  · rfl
  · rename_i h
    rw [← (evlen e).profile_clamp Y t, (evlen e).profile_killed (hy.mono (not_lt.mp h))]
    simp

theorem evlen_tensor_win (e : Eval C) (hy : Killed d Y) (A : FB C) :
    evlen e (Y ⊗ₒ win d A) = evlen e Y * evlen e (win 1 A) := by
  rw [(evlen e).iso (tBraid _ _), evlen_win_tensor _ _ hy, mul_comm]

theorem len_win_tensor_win (A B : FB C) (d : ℝ) :
    len C (win d A ⊗ₒ win d B) = max d 0 * len C (win 1 A ⊗ₒ win 1 B) := by
  rw [← integral_evlen, ← integral_evlen, ← integral_const_mul]
  congr 1
  funext e
  rw [evlen_win_tensor _ _ (killed_win _ _), (evlen e).win_eq B d,
    evlen_win_tensor _ _ (killed_win _ _), mul_left_comm]

end OAI.CategoryTheory.Langlands
