import OAI.Geometry.Skein.Collar.CohomologyComparison
import OAI.Geometry.Skein.Collar.EndpointTransport

/-!
Unary embeddings transport marked objects and their comparison maps.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing

variable {h : PhaseMode}

variable {F : SpatialAlgebra.GlobalDiagram h} {E : SplitDiagram (TermContext (BoundaryColor h))
    DGCat}
    {a b c d : BoundaryColor h}

namespace MarkedObject

def send (p : UnaryEmbedding a b) (x : MarkedObject E a) : MarkedObject E b where
  closedExpression := p.sendClosedExpression x.closedExpression
  wire := p.unaryExpression.uno.obj x.wire
  wire_eq := (p.sendClosedExpression_wire _).trans (congrArg _ x.wire_eq)
  label := (p.liftToClasses E).obj x.label
  label_eq := (p.nullaryValue_sendClosedExpression _ E).trans (congrArg _ x.label_eq)

lemma send_unaryExpression (p : UnaryEmbedding a b) (x : MarkedObject E a) :
    x.send p = x.one p.unaryExpression :=
  ext (p.unaryExpression_act _).symm

lemma Vacuum.send (p : UnaryEmbedding a b) {x : MarkedObject E a} (hx : x.Vacuum) :
    (x.send p).Vacuum := by
  rw [send_unaryExpression]
  exact hx.one _ p.placement.format rfl

lemma classPair_send (p : UnaryEmbedding a c) (q : UnaryEmbedding b d) (x : ClosedExpression a)
    (y : ClosedExpression b) :
    classPair (a := a) (b := b) x.erase y.erase ≫ p.classArrow.pair q.classArrow =
      classPair (p.sendClosedExpression x).erase (q.sendClosedExpression y).erase := by
  rw [p.sendClosedExpression_erase, q.sendClosedExpression_erase]
  refine TermContext.hom_ext (fun i => ?_)
  change Fin 2 at i
  fin_cases i
  · exact UnaryTerm.pair_term₀ ..
  · exact UnaryTerm.pair_term₁ ..

lemma both_send (p : UnaryEmbedding a c) (q : UnaryEmbedding b d) (x : MarkedObject E a)
    (y : MarkedObject E b) :
    (E.map (p.classArrow.active_pair q.classArrow)).obj (x.both y) =
      (x.send p).both (y.send q) := by
  rw [both_stereo, both_stereo, ← SplitDiagram.nullaryObject_comp, classPair_send]
  rfl

end MarkedObject

open OAI.CategoryTheory.DG.MarkedBimodule MarkedObject OAI.CategoryTheory.BigradedDG

namespace ComparisonSpan

variable (S : ComparisonSpan F E)
variable {K : Type*}

lemma send_phaseMorphism (p : UnaryEmbedding a b)
    (x : K → MarkedObject E a) (y : K → MarkedObject E b)
    (hp : ∀ i, (x i).send p = y i)
    (f : geometricFamily F x ⟶ geometricFamily F y)
    (g : classFamily x ⟶ classFamily y)
    (hf : f.map = MarkedDG.strict (SpatialAlgebra.phasedUnary F p.unaryExpression.uno))
    (hg : g.map = MarkedDG.strict (p.liftToClasses E)) :
    f.markedGraph ◆ₛ (S.inducedSpan y).hom ≈ₛ (S.inducedSpan x).hom ◆ₛ g.markedGraph := by
  refine S.one_phaseMorphism x y p.unaryExpression ?_ f g hf ?_
  · intro i
    rw [← hp, send_unaryExpression]
    rfl
  · rw [hg, p.liftToClasses_unaryExpression]

end ComparisonSpan

end

end OAI.Geometry.Skein.Collar
