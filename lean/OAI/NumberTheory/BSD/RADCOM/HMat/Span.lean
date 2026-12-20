module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Span in a positive definite width

Here "span" is length of an interval, unrelated to linear span.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type}

/-- Span of a column (represented by a row here): for `A` positive definite on
`s` and `v` nonzero supported there, how much can be subtracted in that
direction until positive definiteness fails. -/
@[irreducible] def span (A : HMat ι) (s : Finset ι) (v : QRow ι) : ℝ :=
  ((A.restr s)⁻¹.quad (QMat.pick s * v.adj))⁻¹

@[simp] theorem span_zero (A : HMat ι) (s : Finset ι) : A.span s 0 = 0 := by
  simp [span]

end OAI.NumberTheory.BSD.RADCOM.HMat
