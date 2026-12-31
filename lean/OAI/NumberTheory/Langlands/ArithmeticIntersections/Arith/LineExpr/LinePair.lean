module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineTag.LineOver
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
public import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.AFBasic

/-! Pairing tags -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr

open scoped Ac

variable {ι : Type} {C : Ac.{0}} [Tensor C] {R S : Arith}
    (F : TFun C R.B) (G : TFun C S.B) (l : ι → R.UnitForm) (l' : ι → S.UnitForm)
    (H : TFun R.G S.G) (i : TI (F.wgen.seq H) G.wgen)

def pair : Pairing R S H.toAF :=
  fun X L M => ∃ p : LineTag ι F.wgen X, p.eval F l = L ∧ p.over G l' H i.symm = M

theorem pair_additive : (pair F G l l' H i).Additive := by
  rintro _ _ _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
  exact ⟨p.bip q, p.eval_bip .., p.over_bip ..⟩

theorem pair_monoidal : (pair F G l l' H i).Monoidal H.monoidal where
  unit := ⟨.unit, LineTag.eval_unit .., LineTag.over_unit ..⟩
  tensor := by
    rintro _ _ _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p.mul q, p.eval_mul .., p.over_mul ..⟩

theorem pair_expr {X} (e : LineExpr ι X) :
    pair F G l l' H i _ (e.ev F l) ((e.ev G l').reframe (i.app X).symm) :=
  ⟨.ofExpr _ e, LineTag.eval_ofExpr .., LineTag.over_ofExpr ..⟩

theorem pair_line (j : ι) : pair F G l l' H i _ (l j) ((l' j).reframe H.unit) :=
  ⟨.line j, LineTag.eval_line .., LineTag.over_line ..⟩

theorem pair_spans (hF : F.ExprGenerates l) : (pair F G l l' H i).Spans := by
  intro X L
  obtain ⟨Y, e, h⟩ := hF.forms L
  exact ⟨_, _, ⟨_, pair_expr F G l l' H i e⟩, h⟩

theorem pair_degree (a : ℝ)
    (d : ∀ {X} (e : LineExpr ι X) (U), (e.ev F l).d U ≠ ⊥ →
      (e.ev G l').d ((i.app X).hom.push (H.sub U)) = ((a * ((e.ev F l).d U).toReal : ℝ) : EReal)) :
    (pair F G l l' H i).Degree a 0 := by
  rintro X _ _ ⟨p, rfl, rfl⟩ U
  obtain ⟨V,rfl⟩ : ∃ V, p.iso.hom.push V = U := ⟨_, p.iso.hom_epic.push_pull _⟩
  unfold LineTag.eval LineTag.over
  rw [Form.d_reframe_push, zero_mul, add_zero]
  have he : H.sub (p.iso.hom.push V) = (H.iso p.iso).hom.push (H.sub V) :=
    H.sub_push_of_monic p.iso.hom_monic V
  rw [he, Form.d_reframe_push, Form.d_reframe, IsoA.pull_eq_push]
  exact d _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr
