module
public import OAI.NumberTheory.BSD.C11.C.GrLim.Word
public import OAI.NumberTheory.BSD.C11.H.W.Limit
import OAI.NumberTheory.BSD.C11.Mural.Degree
import OAI.NumberTheory.BSD.C11.GradeColumn.QSheet

/-! # Raw degree cone on graded limits -/

public section
namespace OAI.NumberTheory.BSD.C11.RawW.Print.Limit

open ShaFiniteness Stage Obj

private theorem grade_step {I K : Type} [Fintype I] [PartialOrder I] [Fintype K]
    {C : Stage} [C.Full] {X Y : C.Obj}
    {D : QDegree K X.Cut} {E : QDegree K Y.Cut} {m : Mural I X Y}
    (h : D.Grades E m 0)
    {a : X.Cut} (ha : D.reg a ∧ 0 ≤ D.d a) :
    E.reg (m.linear a) ∧ 0 ≤ E.d (m.linear a) := by
  refine ⟨(h.probe 0).reg_linear ha.1, ha.2.trans ?_⟩
  apply QHerm.le_iff.mpr
  intro x
  rw [← D.d_probe, ← E.d_probe]
  have g : (D.probe x).Grades (E.probe x) m 0 := by
    change (D.probe x).Grades _ _ (fun _ => 0)
    simpa only [Pi.zero_apply, QHerm.eval_zero] using h.probe x
  exact g.d_le_linear ha.1

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {B : Stage} [B.Tensor] [B.Full]
variable {R : RawW C} {tr : Transport C B} [tr.Exact] [tr.Monoidal]
variable [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
variable [B.TensorFlat] [B.TensorVol]
variable {p : R.Print tr} {hu : tr.Ultra wFilter} {a : ℝ} {β : Set.Ioc (0 : ℝ) 1}


/-- Cells regular and degree nonnegative before grading pass to this
cone of the grade-transport output (raw grading, before centering). -/
theorem grLimWord_cone (h : p.Limit hu a β)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {s : Type} [Finite s]
    {a₀ : ∀ n, ((C n).copies s (tensor fun _ : J => (R.P n).X)).Cut}
    (ha : ∀ n,
      let D := ((R.P n).initial.col (.of _ _ J)).copies s
      D.reg (a₀ n) ∧ 0 ≤ D.d (a₀ n)) :
    let D := (p.raw.col (.of _ _ J)).copies s
    let x := (p.grLimWord J).cut a₀
    D.reg x ∧ 0 ≤ D.d x := by
  let y n := (((p.gr.book n).mur (.of _ _ (Fin 2) J)).cp s).linear (a₀ n)
  have hy n :
      let D := ((p.gr.raw n).col (.of _ _ J)).copies s
      D.reg (y n) ∧ 0 ≤ D.d (y n) :=
    grade_step (((h.grades.raw n).col_zero (.of _ _ _ J)).copies s) (ha n)
  exact ((h.raw.col_of J).copies s).limit_lower
    (.of_forall fun n => (hy n).1) tendsto_const_nhds
    (.of_forall fun n => (hy n).2)

end OAI.NumberTheory.BSD.C11.RawW.Print.Limit
