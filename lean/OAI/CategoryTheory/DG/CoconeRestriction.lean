import OAI.CategoryTheory.DG.ActionOnCohomology
import OAI.CategoryTheory.DG.GrassmannH.ModuleActions
import OAI.CategoryTheory.DG.SeamModules
import OAI.CategoryTheory.DG.SeamRigidity

/-!
A cocone induces restriction from modules at the target to representations of the module diagram.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor

variable {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}

/-- Coaction with specified legs. -/
structure CoconeRestriction (K : PathRepFunctor) (c : X.barDiagram ⟶ (const _).obj Z) where
  raw : DGModule Z ⥤ ModuleRep (X.algebraRep K) X.moduleDiagram
  atBare (p : s.Node) :
    raw ⋙ ModuleRep.ev _ _ (VertexString.one p) ≅ DGModule.pull (SplitDiagram.leg c p)

def CoconeRestriction.coaction {K : PathRepFunctor} {c : X.barDiagram ⟶ (const _).obj Z}
    (b : CoconeRestriction K c) :
    ModuleCocone (X.algebraRep K) X.moduleDiagram Z :=
  ⟨SplitDiagram.leg c, b.raw, b.atBare⟩

structure CoconeRestrictions (K : PathRepFunctor) where
  restrict {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
      (c : X.barDiagram ⟶ (const _).obj Z) : CoconeRestriction K c

  change {s t : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat}
    {Y : SplitDiagram (TermContext t.Color) DG.DGCat}
      {Z Z' : DG.DGCat} {j : s.Change t} (f : SplitDiagram.BoundaryMap j X Y)
      {c : X.barDiagram ⟶ (const _).obj Z} {c' : Y.barDiagram ⟶ (const _).obj Z'}
      {u : Z ⟶ Z'} (tracks : f.CompatibleLegs c c' u) :
    ModuleCocone.Change (f.algebraRep K) f.moduleDiagram u (restrict c).coaction (restrict c').coaction

  valid {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
      (c : X.barDiagram ⟶ (const _).obj Z) (ready : X.SegalCof) :
    (restrict c).coaction.LiftsToSegalRep

  regular {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
      {c : X.barDiagram ⟶ (const _).obj Z}
      (ready : X.SegalCof) (rig : X.Rigid) (col : IsHocolim (ho c)) :
    (restrict c).coaction.IsDerivedEquivalence

abbrev CoconeRestrictions.coaction {K : PathRepFunctor} (U : CoconeRestrictions K)
    (c : X.barDiagram ⟶ (const _).obj Z) :
    ModuleCocone (X.algebraRep K) X.moduleDiagram Z :=
  (U.restrict c).coaction

/-- The edge action formula. -/
def CoconeRestrictions.CompatibleAction {K : PathRepFunctor} (U : CoconeRestrictions K) : Prop :=
  ∀ {s : Seam.{0}} {X : SplitDiagram (TermContext s.Color) DG.DGCat} {Z : DG.DGCat}
    (c : X.barDiagram ⟶ (const _).obj Z)
    {a : PathColor.SingleEdge s.Node} {x : (a.pointedTarget X.paths).src.Obj}
    {u : (X.moduleDiagram.atVertex a.tgt).Obj} {v : (X.moduleDiagram.atVertex a.src).Obj}
    (b : X.moduleDiagram.ActionInput a.vertexString x u v)
      (w : (a.pointedTarget X.paths).PointedHom x)
    {ν} (_ : SplitDiagram.InLoopImage c b w ν)
    (E : DGModule Z) (h : (U.coaction c).FiberH E u),
  (U.coaction c).RealizesAction E b (K.homologyEquiv X.paths a x w) h (GrassmannH.act E ν h)

end

end OAI.CategoryTheory.DG
