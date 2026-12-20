module
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Degree
public import OAI.NumberTheory.BSD.C11.B.QDegree
public import OAI.NumberTheory.BSD.C11.B.Mix

/-!
# Quaternionic grading means

Some API adapted from `OAI.NumberTheory.BSD.C05.Energy.Grad`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR QHerm
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace QDegree
variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L] (D : QDegree ι L)

/-- Regular endpoints (all vertices regular). -/
def GradingRegular (g : Grading L) : Prop :=
  ∀ i, D.reg (g.lo i) ∧ D.reg (g.hi i)

/-- Mean slope on a step (intended on regular endpoints). -/
def cellMean (g : Grading L) (i : g.I) : QHerm ι :=
  (total (g.Cell i))⁻¹ • (D.d (g.hi i) - D.d (g.lo i))

lemma total_smul_cellMean (g : Grading L) (i : g.I) :
    total (g.Cell i) • D.cellMean g i = D.d (g.hi i) - D.d (g.lo i) := by
  by_cases h : total (g.Cell i) = 0
  · have : g.hi i = g.lo i := congrArg Subtype.val (len_eq_zero.mp h)
    rw [h, zero_smul, this, sub_self]
  exact smul_inv_smul₀ h _

@[simp] lemma gradingRegular_scalar (X : QHerm ι) (hX) (g : Grading L) :
    (D.scalar X hX).GradingRegular g ↔ D.GradingRegular g := Iff.rfl

@[simp] lemma gradingRegular_probe (x : QCol ι) (g : Grading L) :
    (D.probe x).GradingRegular g ↔ D.GradingRegular g := Iff.rfl

lemma cellMean_scalar (X : QHerm ι) (hX) (g : Grading L) (i : g.I) :
    (D.scalar X hX).cellMean g i = ⟪D.cellMean g i, X⟫ := by
  rw [Degree.cellMean, d_scalar, d_scalar, cellMean, real_inner_smul_left,
    inner_sub_left, div_eq_inv_mul]

lemma cellMean_probe (x : QCol ι) (g : Grading L) (i : g.I) :
    (D.probe x).cellMean g i = (D.cellMean g i).eval x := by
  rw [probe, cellMean_scalar, inner_rankOne]

/-- Mass-weighted second moment of quaternionic mixed cell means. -/
def mixSq (g : Grading L) (x y : QCol ι) : ℝ :=
  ∑ i, total (g.Cell i) * ‖(D.cellMean g i).mix x y‖^2

lemma mixSq_coords (g : Grading L) (x y : QCol ι) :
    D.mixSq g x y =
      ∑ j, ∑ i, total (g.Cell i) * ⟪qb j, (D.cellMean g i).mix x y⟫^2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← real_inner_self_eq_norm_sq, ← qb.sum_inner_mul_inner]
  simp only [sq, real_inner_comm]

end QDegree
end OAI.NumberTheory.BSD
