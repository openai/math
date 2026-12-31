module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineTag
public import OAI.NumberTheory.Langlands.PFPost
import OAI.NumberTheory.Langlands.AF.AFIso

/-! Interpretation of tags through tensor functors -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {ι : Type} {C D : Ac.{0}} [Tensor C] [Tensor D]
    {F : TFun C D} {R : Arith}

namespace LineTag

variable {P Q : D} (G : TFun C R.B) (l : ι → R.UnitForm)
    (H : TFun D R.G) (i : TI G.wgen (F.seq H))

def over (p : LineTag ι F P) : Form (H P) :=
  ((p.expr.ev G l).reframe (i.app p.X)).reframe (H.iso p.iso)

theorem over_ofExpr {X : C} (e : LineExpr ι X) :
    over G l H i (ofExpr _ e) = (e.ev G l).reframe (i.app X) := by
  simp only [over, ofExpr, AF.iso_refl]
  exact Form.reframe_refl _

theorem over_bip (p : LineTag ι F P) (q : LineTag ι F Q) :
    (p.bip q).over G l H i = H.pfBip (p.over G l H i) (q.over G l H i) := by
  simp only [over, bip, LineExpr.ev_bip, TI.pf_bip, TFun.seq_pfBip_frame]

theorem over_unit :
    over G l H i unit = H.pfUnit := by
  have he : (LineExpr.wire _).ev G l = G.wgen.pfUnit := (Reform.of G).unit.symm
  simp only [over, unit, he, TI.pf_unit, TFun.seq_pfUnit]

theorem over_mul (p : LineTag ι F P) (q : LineTag ι F Q) :
    (p.mul q).over G l H i = H.pfMul (p.over G l H i) (q.over G l H i) := by
  have h {X Y : C} (e : IsoA X Y) :
      H.iso (F.iso e) = (F.seq H).iso e := rfl
  simp only [over, mul, AF.iso_trans, h, Form.reframe_trans,
    ← i.pf_natural, Product.eval, TI.pf_mul, TFun.seq_pfMul_frame]

theorem over_line (j : ι) :
    over G l H i (line j) = (l j).reframe H.unit := by
  simp only [over, line, LineExpr.ev_shift, Form.vadd_reframe]
  change l j +ᵥ over G l H i unit = _
  rw [over_unit, TFun.pfUnit, ← Form.vadd_reframe]
  exact congrArg (fun x : R.UnitForm => x.reframe H.unit) (add_zero (l j))

end LineTag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
