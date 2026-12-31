module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr.LinePair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireHom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WrapperPairing

/-! Lifting based on line expressions -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr

open scoped Ac

variable {ι : Type} {C : Ac.{0}} [Tensor C] {R S : Arith}
    (F : TFun C R.B) (G : TFun C S.B) (l : ι → R.UnitForm) (l' : ι → S.UnitForm)

public theorem lift [TensorExtension.{0}] [HasDenseExtensions.{0}] [LiftAPI]
    (h : (R.wireOver F).Hom (S.wireOver G)) {a : ℝ}
    (hF : F.ExprGenerates l)
    (hd : Scales F.toAF G.toAF h l l' a)
    (hc : (R.wireOver F).ten.Compat (S.wireOver G).ten h) :
    ∃ m : BasedTMap F G, m.Realizes h ∧ (∀ i, m.unitForm (l i) = l' i) ∧ m.Affine a 0 := by
  obtain ⟨H,i,hH,hi⟩ := extend_wire_hom F G hF.generic h hc
  have d : (pair F G l l' H i).Degree a 0 := by
    apply pair_degree
    intro X e U
    rw [hi]
    exact hd e U
  obtain ⟨m,hp,ha⟩ := LiftAPI.tensor _ _ hH (pair_additive ..)
    d (pair_spans _ _ _ _ _ _ hF) (pair_monoidal ..)
  obtain ⟨j,hj⟩ := m.map.liftTI F G i (fun X =>
    (Form.reframe_eq_iff_reframe_symm _).mpr (hp (pair_expr F G l l' H i (.wire X))).symm)
  refine ⟨m.map.based j, ?_, ?_, ha⟩
  · intro X p
    change (S.gen.iso (j.app X)).hom.push (H.sub p) = h p
    rw [hj, hi]
  · intro j
    change (m.map.form (l j)).reframe H.unit.symm = _
    rw [hp (pair_line ..), ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr
