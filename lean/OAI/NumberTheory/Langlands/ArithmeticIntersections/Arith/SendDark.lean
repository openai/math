module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineSend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds

/-!
# Dark wires across based maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac.{0}} {R S : Arith} {X : C}

theorem BasedAddMap.send_shadow {F : AF C R.B} {G : AF C S.B}
    (m : BasedAddMap F G) {L : Form (F.bundle X).gen}
    (h : L ≤ (F.bundle X).form) :
    m.sub ((F.bundle X).shadow L) = (G.bundle X).shadow (m.sendForm L) := by
  rw [sub,m.sub_shadow _ h]
  exact Bundle.push_shadow (m.bundle (F.bundle X)) ((m.form_mono h).trans_eq (m.form_bundle _))
    _ (m.giso X) (m.ciso X).hom rfl

theorem BasedTMap.sub_dark [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedTMap F G) (X : C) {l : R.UnitForm} (h : l ≤ 0) :
    m.sub ((F.bundle X).dark l) = (G.bundle X).dark (m.unitForm l) := by
  rw [Bundle.dark, m.send_shadow, m.sendForm_vadd, m.sendForm_wire, Bundle.dark]
  exact (Form.vadd_mono h le_rfl).trans_eq (zero_vadd _ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
