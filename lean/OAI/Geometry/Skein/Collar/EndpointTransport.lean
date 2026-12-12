import OAI.CategoryTheory.DG.UnaryAction
import OAI.Geometry.Skein.Collar.ComparisonSpan
import OAI.Geometry.Skein.Collar.UnaryPlacement

/-!
Unary embeddings transport closed expressions and their normalized endpoint labels.
-/

/-! ## `UnaryEmbedding` on normalized endpoints -/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG EnhancedSewing _root_.CategoryTheory Category

variable {h : PhaseMode} {a b c : BoundaryColor h}

namespace Placement

lemma retag_sub_expression {ι κ : Type} [Finite ι] [Finite κ] {a a' : ι → BoundaryColor h}
    {c : κ → BoundaryColor h} (t : Placement a b)
    (f : ∀ i, Expression c (a i)) (g : ∀ i, Expression c (a' i))
    (e : ∀ i, a i = a' i) (hf hg)
    (pin : ∀ i, HEq (f i) (g i)) :
    (t.retag e).expression.sub g hg = t.expression.sub f hf := by
  cases funext e
  cases funext (fun i => eq_of_heq (pin i))
  rfl

end Placement

namespace UnaryEmbedding

def unaryExpression (p : UnaryEmbedding a b) : UnaryExpression a b where
  expression := p.placement.format.expression
  uses := Placement.used_expression _

lemma unaryExpression_uno_e (p : UnaryEmbedding a b) :
    p.unaryExpression.uno.embedding = p.ambient :=
  p.unaryExpression.uno_e _ (p.placement.format.has (i := (0 : Fin 1)) trivial)

lemma unaryExpression_act (p : UnaryEmbedding a b) (x : ClosedExpression a) :
    p.unaryExpression.act x = p.sendExpression x := by
  apply Placement.retag_sub_expression
  intro i
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  rfl

abbrev sendClosedExpression (p : UnaryEmbedding a b) (x : ClosedExpression a) :
    ClosedExpression b :=
  p.sendExpression x

lemma sendClosedExpression_refl (x : ClosedExpression a) :
    (refl a).sendClosedExpression x = x := by
  change (refl a).geometricArrow.apply (x := geometricContext ctx⟦⟧) x = x
  rw [tooth_refl, UnaryTerm.refl_apply]

lemma sendClosedExpression_seq (p : UnaryEmbedding a b) (q : UnaryEmbedding b c)
    (x : ClosedExpression a) :
    (p.seq q).sendClosedExpression x = q.sendClosedExpression (p.sendClosedExpression x) := by
  change (p.seq q).geometricArrow.apply (x := geometricContext ctx⟦⟧) x = _
  rw [tooth_seq, UnaryTerm.comp_apply]
  rfl

lemma sendClosedExpression_wire (p : UnaryEmbedding a b) (x : ClosedExpression a) :
    (p.sendClosedExpression x).wire = p.unaryExpression.uno.obj x.wire := by
  rw [sendClosedExpression, ← unaryExpression_act, UnaryExpression.act_wire]

lemma sendClosedExpression_erase (p : UnaryEmbedding a b) (x : ClosedExpression a) :
    (p.sendClosedExpression x).erase = p.classArrow.apply (x := ctx⟦⟧) x.erase :=
  erase_sendExpression ..

lemma pin_line (p : UnaryEmbedding a b) :
    p.classArrow.singletonMap = termArrow (x := ctx⟦a⟧) (c :=
        b) p.unaryExpression.expression.erase := by
  rw [UnaryTerm.singletonMap_eq_termArrow]
  exact congrArg (termArrow (x := ctx⟦a⟧) (c := b)) (p.placement.erase_format
      (TermContext.only a)).symm

def liftToClasses (p : UnaryEmbedding a b) (E : SplitDiagram (TermContext (BoundaryColor h))
      DGCat) :
    E.obj ctx⟦a⟧ ⟶ E.obj ctx⟦b⟧ :=
  E.map p.classArrow.active_singletonMap

lemma liftToClasses_unaryExpression (p : UnaryEmbedding a b) (E) :
    p.liftToClasses E = E.map p.unaryExpression.erased := by
  simp only [liftToClasses, pin_line]

lemma nullaryValue_sendClosedExpression (p : UnaryEmbedding a b) (x : ClosedExpression a) (E) :
    (E : SplitDiagram _ DGCat).closedTermValue (c := b) (p.sendClosedExpression x).erase =
      (p.liftToClasses E).obj (E.closedTermValue (c := a) x.erase) := by
  rw [sendClosedExpression_erase, SplitDiagram.closedTermValue, ← UnaryTerm.singletonMap_apply,
    E.nullaryObject_comp _ _ p.classArrow.active_singletonMap]
  rfl

end UnaryEmbedding

end

end OAI.Geometry.Skein.Collar
