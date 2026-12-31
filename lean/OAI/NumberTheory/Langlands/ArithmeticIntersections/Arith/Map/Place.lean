module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# The place of the extended arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} (m : Map R S)

/-- Extend the place. -/
def place (v : Place R) : Place S where
  path a := (m.form (v.path a)).reframe m.tg.unit.symm
  weight := v.weight
  weight_pos := v.weight_pos
  path_mono := by exact fun _ _ h => Form.reframe_mono (m.form_mono (v.path_mono h)) _
  path_zero := by
    erw [v.path_zero, m.form_unit, ← Form.reframe_trans,
      show m.tg.unit.trans m.tg.unit.symm = IsoA.refl _ from IsoA.ext (IsoA.hom_inv _),
      Form.reframe_refl]
  path_add a b := by
    rw [v.path_add, m.form_reframe, m.form_tensor, Form.tensor_reframe]
    simp only [← Form.reframe_trans]
    congr 1
    apply IsoA.ext
    let z := tUnit R.G
    let e := m.tg.unit.tensor (IsoA.refl (m.g z))
    apply e.hom_isIso.cancel_left.mp
    change (m.tg.unit.hom ▷ₐ m.g z) ≫ₐ ((m.tg.mul z z).hom ≫ₐ m.g.map (tLUnit z).hom) ≫ₐ
        m.tg.unit.inv =
      (m.tg.unit.hom ▷ₐ m.g z) ≫ₐ (m.tg.unit.inv ⊗ₐ m.tg.unit.inv) ≫ₐ _
    erw [← Mor.seq_assoc, m.tg.lunit, ← Mor.seq_assoc (m.tg.unit.hom ▷ₐ _), tMap_seq_tMap,
      IsoA.hom_inv, Mor.aid_seq, tLUnit_nat]
  path_deg a := by
    rw [← v.path_deg, AddMap.form, Bundle.reframe_form]
    let A := (m.bundle (v.path a).rep).reframe m.tg.unit.symm
    exact (S.deg_iso (A.integral_ofRep.liftIso (A := A.form.rep) (B := A)
      (e := IsoA.refl _) A.integral_toRep)).trans
      (m.deg_eq _)

@[simp] theorem weight_place (v : Place R) : (m.place v).weight = v.weight := rfl

theorem path_place (v : Place R) (a : ℝ) :
    (m.place v).path a = (m.form (v.path a)).reframe m.tg.unit.symm := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
