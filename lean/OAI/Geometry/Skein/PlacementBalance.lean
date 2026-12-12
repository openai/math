import OAI.Geometry.Skein.Collar.PairedMarks
import OAI.Geometry.Skein.SeamClosure

/-!
Sliding a placement across a seam yields a balanced square after forgetting phases.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing Collar SeamGrammar SeamAction

variable {h : PhaseMode}

namespace Collar

abbrev UnaryExpression.envelopeMap {a b : BoundaryColor h} (t : UnaryExpression a b) :
    ActiveCat.mk ctx⟦a⟧ ⟶ ActiveCat.mk ctx⟦b⟧ :=
  ⟨_, t.erased⟩

abbrev BinaryExpression.envelopeMap {a b c : BoundaryColor h} (t : BinaryExpression a b c) :
    ActiveCat.mk ctx⟦a, b⟧ ⟶ ActiveCat.mk ctx⟦c⟧ :=
  ⟨_, t.erased⟩

private theorem pack {a b c d : BoundaryColor h}
    (t : BinaryExpression a b c) (f : UnaryExpression c d) (x : ClosedExpression a)
      (y : ClosedExpression b) :
    (erase h).raw.map (geometricArrow (f.act (t.act x y))) =
      (erase h).raw.map (geometricPair x y) ≫ (t.envelopeMap ≫ f.envelopeMap).underlying := by
  rw [UnaryExpression.geometricArrow_act, BinaryExpression.geometricArrow_act, Category.assoc,
      Functor.map_comp,
    Functor.map_comp]

  erw [erase_geometricArrow t.expression, erase_geometricArrow f.expression]
  rfl

lemma erase_pair {a b c c' d : BoundaryColor h}
    {t : BinaryExpression a b c} {u : BinaryExpression a b c'} {f : UnaryExpression c d}
      {g : UnaryExpression c' d}
    (e : t.envelopeMap ≫ f.envelopeMap = u.envelopeMap ≫ g.envelopeMap)
    (x : ClosedExpression a) (y : ClosedExpression b) :
    (f.act (t.act x y)).erase = (g.act (u.act x y)).erase := by
  have h : (erase h).raw.map (geometricArrow (f.act (t.act x y))) =
      (erase h).raw.map (geometricArrow (g.act (u.act x y))) := by rw [pack,pack,e]
  have k := congrArg (fun f => f.term (0 : Fin 1)) h
  exact k

end Collar

namespace EnhancedSewing.Seam.Split

open OAI.CategoryTheory.DG.Seam
variable {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} {σ : EnhancedSewing.Seam w Y}
variable (c : σ.Split)

abbrev evaluate := c.cutLabeling.preservesSlots.toPreservesCuts.activeCat

variable (u : SideAttachment true) (v : SideAttachment false) (p q r : (incidenceDiagram h Y).Node)

lemma evaluate_left :
    c.evaluate.map (left p q r) = (c.leftOperation p q r u).envelopeMap :=
  ActiveCat.Hom.ext (c.map_left (incidenceDiagramMarkingAssignment h Y) u p q r)

lemma evaluate_right :
    c.evaluate.map (right p q r) = (c.rightOperation p q r v).envelopeMap :=
  ActiveCat.Hom.ext (c.map_right (incidenceDiagramMarkingAssignment h Y) v p q r)

lemma evaluate_close :
    c.evaluate.map (close p trivial) = (c.closeOperation p).envelopeMap :=
  ActiveCat.Hom.ext (c.map_close (incidenceDiagramMarkingAssignment h Y) p trivial)

lemma cancel :
    (c.leftOperation p q p u).envelopeMap ≫ (c.closeOperation p).envelopeMap =
      (c.rightOperation q p q v).envelopeMap ≫ (c.closeOperation q).envelopeMap := by
  rw [← evaluate_left, ← evaluate_right, ← evaluate_close, ← evaluate_close]
  erw [← Functor.map_comp, ← Functor.map_comp, Seam.balance]

lemma erase_close_left_eq_right (x : ClosedExpression (intervalColor p q))
    (y : ClosedExpression (c.cutColor q p)) :
    ((c.closeOperation p).act ((c.leftOperation p q p u).act x y)).erase =
      ((c.closeOperation q).act ((c.rightOperation q p q v).act x y)).erase :=
  erase_pair (c.cancel ..) x y

variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

lemma cancel_bc [BarGluing.HasBarGluing] (a : SatisfiesExcision E) :
    TwoSidedBeckChevalley (E.map (c.leftOperation p q p u).erased)
      (E.map (c.rightOperation q p q v).erased)
      (E.map (c.closeOperation p).erased) (E.map (c.closeOperation q).erased) := by
  change TwoSidedBeckChevalley (E.activeCat.map (c.leftOperation p q p u).envelopeMap)
    (E.activeCat.map (c.rightOperation q p q v).envelopeMap)
    (E.activeCat.map (c.closeOperation p).envelopeMap) (E.activeCat.map (c.closeOperation q).envelopeMap)
  rw [← evaluate_left, ← evaluate_right, ← evaluate_close, ← evaluate_close]
  exact a.bc c p q

end EnhancedSewing.Seam.Split

end

end OAI.Geometry.Skein
