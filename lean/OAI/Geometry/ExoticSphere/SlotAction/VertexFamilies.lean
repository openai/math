import OAI.Geometry.ExoticSphere.SlotAction.AmbientComparison
import OAI.Geometry.ExoticSphere.SlotAction.ComparisonSpans
import OAI.Geometry.ExoticSphere.SlotAction.DiagramLocalization
import OAI.Geometry.ExoticSphere.SlotAction.GeometricRealization

/-!
Families of vertex inputs lift to the ambient comparison and preserve the prescribed evaluations.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG _root_.CategoryTheory
open OAI.CategoryTheory.BigradedDG.Morita.Pointed CollarSlots.SlotAtlas Sweep

open Skein.EnhancedSewing Decomposition Charge.Collar
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence Manifold.TorusGluing
open ContextPresentation

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
    (AnnularWords.vacuumEnd AnnularWords.models R) ()}
variable {D : CylinderOps}

variable {X : SplitDiagram (TermContext Color) DGCat} {T : GluingSquare.Denominators X}
variable {W : SlotGeometry O} {F : CollarData H D pin P}

structure VertexFamilyLift (p : DiagramLocalization X T)
    (k : GeometricRealization X R .lifted (CollarSlots.chamber O))
    (q : LocalizedAmbient F W) (b : Bool) where
  vertexTuple : VertexWires b P → (X.obj (GluingSquare.Vertices' b).ctx).Obj
  project_vertexTuple (x i) :
    X.componentAt (GluingSquare.Vertices' b) i (vertexTuple x) = (k.k (.vertex i)).obj (x i)
  zero :
    vertexTuple (fun _ => emptyTangle) = X.distinguishedObj (GluingSquare.Vertices' b).ctx
  z : CategoryTheory.BigradedDG.Morita.IndexedCategory (VertexWires b P)
  ambientMap : z.bundled.dgCategory ⟶ (q.localization b).target.bundled.dgCategory
  ambientMap_obj (x) : ambientMap.obj x = W.zeroWidthWire b D x
  actionMap : z.bundled.dgCategory ⟶ p.V.obj ctx⟦.ambient b⟧
  actionMap_obj (x) :
    actionMap.obj x = (GluingSquare.fromVertices p.V b).obj
      ((p.localizeVertices.app (GluingSquare.Vertices b).ctx).obj (vertexTuple x))
  ambientMap_weakEq : WeakEq ambientMap
  fill : WeakEq actionMap

variable {p : DiagramLocalization X T}
variable {k : GeometricRealization X R .lifted (CollarSlots.chamber O)}
variable {q : LocalizedAmbient F W} {b : Bool}

theorem SegalReplacement.south_dense (g : SegalReplacement p.V) (b : Bool) :
    (g.Y.obj ctx⟦.ambient b⟧).bundled.Generates (GluingSquare.fromVertices g.Y b).obj := by
  rw [CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff]
  intro z
  apply (CategoryTheory.BigradedDG.Morita.BundledCategory.Generates.builtFrom
      (g.weakEquivalence _).2 z).mono
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := p.south_surj b x
  exact ⟨(g.f.app (GluingSquare.Vertices' b).ctx).obj y,
    congrArg (fun h => h.obj y)
      (g.f.natural_totalMap (GluingSquare.Vertices' b) (GluingSquare.Ambient b) (GluingSquare.total_glueVertices b)).symm⟩

namespace VertexFamilyLift
variable (h : VertexFamilyLift p k q b) (g : SegalReplacement p.V)

private abbrev ambient (q : LocalizedAmbient F W) (b) :=
  (q.localization b).perfectPointedEnd H (emptyThinWire R D (W.site b))

private abbrev baseObject := atObject h.z (fun _ => emptyTangle)

private abbrev target (b : Bool) : PointedCategory :=
  ⟨(g.Y.obj ctx⟦.ambient b⟧).bundled, g.Y.distinguishedObj ctx⟦.ambient b⟧⟩

private theorem map_vacuum :
    h.ambientMap.obj (fun _ => emptyTangle) = emptyThinWire R D (W.site b) := by
  rw [h.ambientMap_obj, W.zeroWidthWire_vacuum]

private def comparisonToAmbient : PointedFunctor h.baseObject (VertexFamilyLift.ambient q b).tgt :=
  PointedFunctor.strict _ _ h.ambientMap h.map_vacuum ≫ᵥ (VertexFamilyLift.ambient q b).embed

private theorem drip :
    (p.localizeVertices.app (GluingSquare.Vertices b).ctx).obj (X.distinguishedObj
        (GluingSquare.Vertices' b).ctx) =
      p.V.distinguishedObj (GluingSquare.Vertices' b).ctx := by
  have e := p.localizeVertices.distinguishedObj_natural (GluingSquare.Vertices b).ctx
  have ex :
      (GluingSquare.signedColor X).distinguishedObj (GluingSquare.Vertices b).ctx =
        X.distinguishedObj (GluingSquare.Vertices' b).ctx :=
    X.distinguishedObj_pull GluingSquare.rename.preservesSlots.toPreservesCuts _
  have ey :
      (GluingSquare.signedColor p.V).distinguishedObj (GluingSquare.Vertices b).ctx =
        p.V.distinguishedObj (GluingSquare.Vertices' b).ctx :=
    p.V.distinguishedObj_pull GluingSquare.rename.preservesSlots.toPreservesCuts _
  rw [ex, ey] at e
  exact e

private theorem clear :
    h.actionMap.obj (fun _ => emptyTangle) = p.V.distinguishedObj ctx⟦.ambient b⟧ := by
  rw [h.actionMap_obj, h.zero, drip]
  exact p.V.map_distinguishedObj ((GluingSquare.Vertices' b).act (GluingSquare.Ambient b)
      (GluingSquare.total_glueVertices b))

private def compositeComparison : PointedFunctor h.baseObject (target g b) :=
  PointedFunctor.strict _ _ (h.actionMap ≫ g.f.app ctx⟦.ambient b⟧)
    ((congrArg _ h.clear).trans (g.f.distinguishedObj_natural ctx⟦.ambient b⟧))

private def hasGeneratingFamily : ComparisonSpan h.comparisonToAmbient (h.compositeComparison g) :=
  ComparisonSpan.ofMorita
    ((strict_splitContexts _ _ h.ambientMap_weakEq).compose (VertexFamilyLift.ambient q b).morita)
    (strict_splitContexts _ _ (h.fill.comp (g.weakEquivalence _)))
      (VertexFamilyLift.ambient q b).complete (g.perfectClosed (.ambient b))

def ambientComparison : AmbientComparison g.Y b ((q.localization b).perfectCategory H)
    (((q.localization b).perfectHull H).includeObj (emptyThinWire R D (W.site b))) where
  ambient := (h.hasGeneratingFamily g).pt
  dense := g.south_dense b

attribute [local irreducible] ComparisonSpan.pt PointedFunctor.strict KernelClass.Represents
  PointedFunctor.compose

private theorem sends (x : VertexWires b P) :
    h.comparisonToAmbient.Represents x (((q.localization b).toPerfect H).obj
        (W.zeroWidthWire b D x)) := by
  rw [← h.ambientMap_obj]
  exact PointedFunctor.represents_compose (PointedFunctor.represents_strict (X := h.baseObject)
      (Y := (q.localization b).pointedEnd (emptyThinWire R D (W.site b))) h.ambientMap h.map_vacuum x)
    ((q.localization b).perfectPointedEnd_maps_obj H (emptyThinWire R D (W.site b)) _)

private theorem compositeComparison_represents (x : VertexWires b P) :
    (h.compositeComparison g).Represents x ((h.actionMap ≫ g.f.app ctx⟦.ambient b⟧).obj x) :=
  PointedFunctor.represents_strict (X := h.baseObject) (Y := target g b)
    (h.actionMap ≫ g.f.app ctx⟦.ambient b⟧)
    ((congrArg _ h.clear).trans (g.f.distinguishedObj_natural ctx⟦.ambient b⟧)) x

theorem trace (x : VertexWires b P) :
    (g.Y.obj ctx⟦.ambient b⟧).bundled.Isomorphic
      ((h.ambientComparison g).ambient.obj (((q.localization b).toPerfect H).obj
            (W.zeroWidthWire b D x)))
      ((GluingSquare.fromVertices g.Y b).obj ((g.f.app (GluingSquare.Vertices' b).ctx).obj
        ((p.localizeVertices.app (GluingSquare.Vertices b).ctx).obj (h.vertexTuple x)))) := by
  have e : (h.actionMap ≫ g.f.app ctx⟦.ambient b⟧).obj x =
      (GluingSquare.fromVertices g.Y b).obj ((g.f.app (GluingSquare.Vertices' b).ctx).obj
        ((p.localizeVertices.app (GluingSquare.Vertices b).ctx).obj (h.vertexTuple x))) := by
    change (g.f.app _).obj (h.actionMap.obj x) = _
    rw [h.actionMap_obj]
    exact congrArg (fun k => k.obj ((p.localizeVertices.app (GluingSquare.Vertices b).ctx).obj
          (h.vertexTuple x)))
      (g.f.natural_totalMap (GluingSquare.Vertices' b) (GluingSquare.Ambient b) (GluingSquare.total_glueVertices b))
  rw [← e]
  exact (h.hasGeneratingFamily g).like (h.sends x) (h.compositeComparison_represents g x)

end VertexFamilyLift

end SlotAction

end

end OAI.Geometry.ExoticSphere
