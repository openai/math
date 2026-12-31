module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso.Kernel
public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.CategoryTheory.Langlands.WinPP
import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Flat window specialization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {t : ℝ} (ht : 0 < t)

@[instance_reducible] private def port (ht : 0 < t) : Porthole (win t : AF (FB C) C) where
  ten := winTensorPP C t
  W := t
  pos := ht
  unit := by
    obtain ⟨e⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure (evalLaw C)
    rw [(len C).win_eq, max_eq_left ht.le, ← evlen_eq_scalar e]
    exact (congrArg (t * ·) (TailTensor.evlen_unit e)).trans (mul_one _)
  sz {X} s Y := by
    rw [(len C).win_eq Y, max_eq_left ht.le, mul_div_cancel_left₀ _ ht.ne']
    exact sb_tensor_win Y (by intro e; rw [evlen_eq_scalar]) (killed_win t X) s

variable [GenericSeed.{0}] [LengthComplete C]

private theorem flat {X : FB C} (x : Sb (gen C X)) :
    (port ht).sys.Flat (X := X) (genRed t x) := by
  obtain ⟨_,Y,_,q,h,rfl⟩ := gen_lift_cut x
  rw [h.gen.exact.range, genRed_ker h.epi]
  apply flat_kernel _ q
  · change ((win t).map q).push ⊤ = ⊤
    rw [Mor.push_top, (h.epi t).range]
  · intro Z U
    change Sb (win t Z) at U
    change ((win t).map (q ▷ₐ Z)).push ((winTensorPP C t).lcyl X (Y := Z) U) =
      (winTensorPP C t).lcyl Y (Y := Z) U
    rw [winTensorPP_lcyl, winTensorPP_lcyl]
    change (((win t).map q) ⊗ₐ aid (win t Z)).push _ = _
    rw [Sb.push_tensor, Mor.push_top, (h.epi t).range, Mor.aid_push]

theorem port_flat {N : Ac.{0}} [Tensor N] (F : TFun N (FB C))
    {X : N} (x : Sb (gen C (F X))) :
    (Low.port F ht).sys.Flat (X := X) (genRed t x) :=
  flat_pull (port ht).sys F _ (flat ht x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
