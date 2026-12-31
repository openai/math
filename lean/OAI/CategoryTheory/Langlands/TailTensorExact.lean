module

public import OAI.CategoryTheory.Langlands.TailTensorLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Exactness of tensoring with a window
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]

variable {X Y : C} {d : ℝ}

/-- Uses right exactness (no hypothesis on source).

This is an important rank scaling identity, usable even
when the evaluated length is not faithful. -/
theorem evrk_win_tensor (e : Eval C) (A : FB C) (f : Mor X Y) (hy : Killed d Y) :
    (evlen e).rk (win d A ◁ₐ f) = evlen e (win 1 A) * (evlen e).rk f := by
  obtain ⟨h,k⟩ := tLeft_rightExact (win d A) f.exact_range f.range.proj_epic
  have c : Killed d f.range.quot := hy.epic f.range.proj_epic
  have e1 := (evlen e).rk_add h
  rw [(evlen e).rk_epic k] at e1
  change _ + evlen e (win d A ⊗ₒ f.range.quot) = evlen e (win d A ⊗ₒ Y) at e1
  rw [evlen_win_tensor _ _ hy, evlen_win_tensor _ _ c, ← (evlen e).sb_add_quot f.range,
    mul_add] at e1
  exact add_right_cancel e1

theorem monic_win_tensor (A : FB C) (hy : Killed d Y) {f : Mor X Y} (hf : f.Monic) :
    (win d A ◁ₐ f).Monic := by
  apply (len_faithful C).monic_of_rk
  unfold Length.rk Length.sb
  rw [← integral_evlen, ← integral_evlen]
  congr 1
  funext e
  change (evlen e).rk _ = _
  rw [evrk_win_tensor e _ _ hy, (evlen e).rk_monic hf, evlen_win_tensor _ _ (hy.monic hf)]

theorem monic_tensor_win (A : FB C) (hy : Killed d Y) {f : Mor X Y} (hf : f.Monic) :
    (f ▷ₐ win d A).Monic := by
  apply Mor.Monic.of_seq (g := (tBraid ..).hom)
  rw [tBraid_nat]
  exact (IsoA.hom_monic _).seq (monic_win_tensor A hy hf)

end OAI.CategoryTheory.Langlands
