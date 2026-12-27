module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PeriodImpl

/-!
# Period formulas
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
open Module

section
variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

theorem period_pos : 0 < A.period := by
  exact Neron.Impl.period_pos A

theorem period_ne_zero : A.period ≠ 0 := A.period_pos.ne'

theorem period_eq_det_arch {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ A.archLattice) (b₀ : Basis ι ℝ A.archLie)
    (hb₀ : Submodule.span ℤ (Set.range b₀) = A.neronLattice) :
    A.period = A.archComponents * |b₀.det (fun i => (b i).val)| := by
  exact Neron.Impl.period_eq_det_arch A b b₀ hb₀

end

variable (A : AV ℚ)

/-- Period over ℚ from the matrix of real period vectors in any Néron basis. -/
theorem period_eq_det' {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ A.realLattice) (b₀ : Basis ι ℚ A.Lie) (hb₀ : A.IsNeronBasis b₀) :
    A.period = A.realComponents * |(A.lieBasisOver ℝ b₀).det (fun i => (b i).val)| := by
  exact Neron.Impl.period_eq_det' A b b₀ hb₀

/-- Period over ℚ in the chosen Néron basis. -/
theorem period_eq_det (b : Basis (Fin A.dim) ℤ A.realLattice) :
    A.period = A.realComponents *
      |(A.lieBasisOver ℝ A.neronBasis).det (fun i => (b i).val)| :=
  A.period_eq_det' _ _ A.neronBasis_spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
