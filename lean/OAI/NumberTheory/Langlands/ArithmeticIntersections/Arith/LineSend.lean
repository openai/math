module

public import OAI.NumberTheory.Langlands.LineExpr
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.BipSeq

/-! Interpretation and based maps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac.{0}} {R S : Arith} {X Y : C}

namespace BasedAddMap

variable {F : AF C R.B} {G : AF C S.B} (m : BasedAddMap F G)

def sendForm (L : Form (F.bundle X).gen) : Form (G.bundle X).gen :=
  (m.form L).reframe (m.giso X)

@[simp] theorem sendForm_wire (X : C) :
    m.sendForm (F.bundle X).form = (G.bundle X).form := by
  rw [sendForm, m.form_bundle, reframe_giso]

@[simp] theorem sendForm_bipForm (L : Form (F.bundle X).gen) (M : Form (F.bundle Y).gen) :
    m.sendForm (F.bipForm L M) = G.bipForm (m.sendForm L) (m.sendForm M) := by
  unfold sendForm AF.bipForm
  rw [m.form_reframe, Form.bip_reframe, ← m.form_bip]
  simp only [← Form.reframe_trans]
  congr 1
  have he := m.gAI.app_bip X Y
  rw [AF.seq_bipIso _ m.g, gAI_app, gAI_app, gAI_app] at he
  have he' := congrArg (fun i => ((m.g.iso ((F.seq R.gen).bipIso X Y)).symm.trans i).trans
    ((G.seq S.gen).bipIso X Y).symm) he
  simp only [IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.trans_refl] at he'
  rw [← IsoA.trans_assoc (IsoA.symm _) (m.g.iso _), IsoA.symm_trans_self,
    IsoA.refl_trans] at he'
  rw [IsoA.trans_assoc]
  exact he'


end BasedAddMap

variable [Tensor C] {F : TFun C R.B} {G : TFun C S.B} {ι : Type}

namespace BasedTMap

variable (m : BasedTMap F G)

theorem sendForm_vadd (l : R.UnitForm) (L : Form (F.bundle X).gen) :
    m.sendForm (l +ᵥ L) = m.unitForm l +ᵥ m.sendForm L := by
  unfold BasedAddMap.sendForm
  rw [m.form_vadd, Form.vadd_reframe]

theorem sendForm_line {l : ι → R.UnitForm} {l' : ι → S.UnitForm}
    (hl : ∀ i, m.unitForm (l i) = l' i) (e : LineExpr ι X) :
    m.sendForm (e.eval F.toAF l) = e.eval G.toAF l' := by
  induction e with
  | wire => rw [LineExpr.eval, LineExpr.eval, m.sendForm_wire]
  | shift i _ ih => rw [LineExpr.eval, LineExpr.eval, sendForm_vadd, ih, hl]
  | bip _ _ ih ih' => rw [LineExpr.eval, LineExpr.eval, m.sendForm_bipForm, ih, ih']

end BasedTMap

theorem BasedMap.d_sendForm (m : BasedMap F G) (h : m.CutExact)
    (L : Form (F.bundle X).gen) (p : (F.bundle X).Cut) :
    (m.sendForm L).d (m.cut p) = L.d p := by
  rw [BasedAddMap.sendForm, BasedAddMap.cut, Form.d_reframe_push, AddMap.form, Bundle.d_form]
  exact h _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
