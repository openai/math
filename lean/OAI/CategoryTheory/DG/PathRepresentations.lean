import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.CategoryTheory.DG.DiagramRepresentations
import OAI.CategoryTheory.DG.PointedCospans

/-!
A representation functor on paths assigns a module diagram to an algebra diagram, compatibly with
change of vertices.
-/

/-! ## Specification of the K kernel constructor -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

variable {V W U : Type} {j : V → W} {k : W → U}
  {X : PathColor.Diagram V} {Y : PathColor.Diagram W} {Z : PathColor.Diagram U}

def SplitDiagram.PreservesSectionsCof {J : Type*} [Category* J] [HasProjections J]
    (P : SplitDiagram J DG.DGCat) :
    Prop :=
  ∀ ⦃x y : J⦄ ⦃f : x ⟶ y⦄ (a : Active f) (r : y ⟶ x), f ≫ r = 𝟙 _ → cof DG.DGCat (P.map a)

structure SplitDiagram.SegalCof {J : Type*} [Category* J] [HasProjections J]
    (P : SplitDiagram J DG.DGCat) :
    Prop where
  segal : P.Segal
  preservesSectionsCof : P.PreservesSectionsCof

theorem SplitDiagram.SegalCof.pull {J K : Type*} [Category* J] [HasProjections J] [Category* K]
    [HasProjections K]
    {g : J ⥤ K} {P : SplitDiagram K DG.DGCat}
    (h : P.SegalCof) (s : PreservesCuts g) : (s.pullObj P).SegalCof :=
  ⟨h.segal.pull s, fun _ _ _ a r e => h.preservesSectionsCof (s.active a) (g.map r)
    (by rw [← g.map_comp,e,g.map_id])⟩

structure PathRepFunctor where
  make {V : Type} (X : PathColor.Diagram V) : AlgebraRep ((PathColor.double V).realize X)
  map {V W : Type} {j : V → W} {X : PathColor.Diagram V} {Y : PathColor.Diagram W}
      (u : PathColor.DiagramMap j X Y) :
    AlgebraRep.Map u.doubled (make X) (make Y)
  id {V : Type} (X : PathColor.Diagram V) : map (.refl X) = (make X).refl
  comp {V W U : Type} {j : V → W} {k : W → U} {X : PathColor.Diagram V} {Y : PathColor.Diagram W} {Z : PathColor.Diagram U}
      (u : PathColor.DiagramMap j X Y) (v : PathColor.DiagramMap k Y Z) :
    map (u.comp v) = (map u).comp (map v)
  segal {V : Type} {X : PathColor.Diagram V} (h : X.SegalCof) :
    (make X).Segal
  quasi {V W : Type} {j : V → W} {X : PathColor.Diagram V} {Y : PathColor.Diagram W}
      (h : X.SegalCof) (h' : Y.SegalCof) (u : PathColor.DiagramMap j X Y)
      (w : ∀ x, WeakEq (u.app x)) :
    (map u).Quasi

  homologyEquiv {V : Type} (X : PathColor.Diagram V) (s : PathColor.SingleEdge V) (a) :
    (s.pointedTarget X).PointedHom a ≃ GrassmannH (((make X).obj s.vertexString).C a)
  homologyEquiv_nat {V W : Type} {j : V → W} {X : PathColor.Diagram V} {Y : PathColor.Diagram W}
      (u : PathColor.DiagramMap j X Y) (s : PathColor.SingleEdge V) (a) (f : (s.pointedTarget X).PointedHom a) :
    GrassmannH.arrow (((map u).app s.vertexString).app a) (homologyEquiv X s a f) =
    homologyEquiv Y (s.relabel j) _ ((u.compositionMap s).send rfl f)

end

end OAI.CategoryTheory.DG
