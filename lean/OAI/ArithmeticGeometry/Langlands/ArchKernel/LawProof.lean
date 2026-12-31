module

public import OAI.ArithmeticGeometry.Langlands.ArchKernel.ShiftLaw.Law
public import OAI.ArithmeticGeometry.Langlands.ArchKernel.LimitProof
import OAI.ArithmeticGeometry.Langlands.ArchKernel.Block
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.ArchReal

/-!
# Local shift law from blocks
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open NumberTheory.Langlands

open LocalWeil Complex
open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

lemma radialValue_add {f g : LocalWeil K → ℂ} (hf : Continuous f)
    (hg : Continuous g) {x : ℝ} (hx : x ≠ 0) :
    radialValue (fun w => f w + g w) x = radialValue f x + radialValue g x := by
  unfold radialValue
  apply mix_add _ hx <;> fun_prop

/-- The positive radial identity works even in the nonunitary case,
using the dual instead of the complex conjugate parameter. -/
theorem radial_dual (P : Param (LocalWeil K)) {x : ℝ} (hx : 0 < x) :
    radialValue P.dual.char x = radialKernel P.shifts x := by
  induction P using Param.arch_induction with
  | zero => simp [radialValue, mix, radialKernel]
  | block b hd =>
    have hd' : b.dual.degree = absDegree K := by simpa
    rw [ArchBlock.dual_param, Param.shifts_param hd, radialValue]
    simp_rw [sheetJ, sheet_apply, ArchBlock.char_param_ofComplex hd',
      ArchBlock.char_param_neg hd']
    rw [← hd]
    exact mix_block hx _
  | add A B ha hb =>
    rw [Param.shifts_add, radialKernel_add, ← ha, ← hb, Param.dual_add, Param.char_add]
    exact radialValue_add A.dual.continuous_char B.dual.continuous_char hx.ne'

theorem positive_dual (P : Param (LocalWeil K)) : PositiveLimit P.dual.char P.shifts :=
  positiveLimit_of_radial P.dual.continuous_char (by simp) (fun _ => radial_dual _)

theorem positive_unitary (E : URep.Class (LocalWeil K)) :
    PositiveLimit (fun w => conj (E.char w)) E.toParam.shifts := by
  have e : (fun w => conj (E.char w)) = E.toParam.dual.char := by
    ext w
    rw [Param.char_dual, E.char_toParam, E.char_inv]
  rw [e]
  exact positive_dual _

theorem shiftLaw : ShiftLaw where
  positive _ := positive_unitary
  full _ _ _ _ E :=
    (positive_unitary E).full (by rw [← digammaℝ_conj, map_one])
      (continuous_conj.comp E.continuous_char) (fun w => congrArg conj (E.char_inv w))

end OAI.ArithmeticGeometry.Langlands.ArchKernel
