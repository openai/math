module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineSend
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! Testing exact preservation of cut degrees on line expressions -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {C : Ac.{0}} {R S : Arith} {ι : Type}

theorem BasedAddMap.reflectsRat_of_expr {F : AF C R.B} {G : AF C S.B}
    (m : BasedAddMap F G) {l : ι → R.UnitForm} (hg : F.ExprGenerates l)
    (h : ∀ ⦃X⦄ (e : LineExpr ι X) (p : (F.bundle X).Cut),
      (m.sendForm (e.eval F l)).Rational (m.cut p) → (e.eval F l).Rational p) :
    m.ReflectsRat := by
  intro A p hp
  obtain ⟨X,e,q,hq⟩ := hg.forms A.form
  rw [← A.rational_form, ← hq.rational_pull]
  apply h
  rw [← Form.d_ne_bot, sendForm, cut, Form.d_reframe_push, Form.d_ne_bot,
    m.exactG.sub_sq_pull, (m.segment hq).rational_pull, m.form_bundle, Bundle.rational_form]
  exact hp

variable [Tensor C] {F : TFun C R.B} {G : TFun C S.B}

theorem BasedMap.cutExact_of_expr (m : BasedMap F G)
    {l : ι → R.UnitForm} (hg : F.ExprGenerates l)
    {l' : ι → S.UnitForm} (hl : ∀ i, m.unitForm (l i) = l' i)
    (h : ∀ ⦃X⦄ (e : LineExpr ι X) (p : (F.bundle X).Cut),
      (e.eval G.toAF l').d (m.cut p) = (e.eval F.toAF l).d p) :
    m.CutExact := by
  refine m.cutExact_of_reflects (m.reflectsRat_of_expr hg fun X e p => ?_)
  rw [m.sendForm_line hl, ← Form.d_ne_bot, ← Form.d_ne_bot, h]
  exact id

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
