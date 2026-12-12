import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.Cylinder.PositiveSites
import OAI.Geometry.Skein.PairedProjections
import OAI.Geometry.Skein.PairingDiagrams

/-!
A family of paths in boundary labels determines a realization diagram. Reversing paths gives the
reflected leg of the cup pairing.
-/

namespace OAI.Geometry.Skein.CupDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.PathColor hiding Diagram

variable {D : ColorQuiver} {J : Type*} [Category* J] [HasProjections J]
  {R : J ⥤ J}

structure PathRealization (D : ColorQuiver) (J : Type*) [Category* J] [HasProjections J] where
  functor (i) : OrderedContext (PathColor (D.Colors i)) ⥤ J
  preservesCuts (i) : PreservesCuts (functor i)
  transport : ∀ {i j} (f : D.Edge i j), functor i ⟶ change (D.mapColors f) ⋙ functor j
  active : ∀ {i j} (f : D.Edge i j) x, Active ((transport f).app x)

namespace PathRealization

variable (H : PathRealization D J)
    {X Y T U : SplitDiagram J DGCat}

def pathDiagramFamily (X : SplitDiagram J DGCat) : PathDiagramFamily D where
  obj i := (H.preservesCuts i).pullObj X
  map {i j} f := PathColor.DiagramMap.ofHom
    (((H.preservesCuts i).pullNat DGCat
      ((change_trim _).preservesSlots.toPreservesCuts.comp (H.preservesCuts j))
      (H.transport f) (H.active f)).app X)

def pathDiagramFamilyMap (f : X ⟶ Y) :
    (H.pathDiagramFamily X).Map D.refl (H.pathDiagramFamily Y) where
  app i := PathColor.DiagramMap.vertical (((H.preservesCuts i).pull DGCat).map f)
  natural g := .of_eq (PathColor.DiagramMap.ext (funext fun x => f.natural (H.active g x)))

lemma segalCof (h : X.SegalCof) : (H.pathDiagramFamily X).SegalCof :=
  fun i => h.pull (H.preservesCuts i)

lemma weak {f : X ⟶ Y} (w : WeakEq f) : (H.pathDiagramFamilyMap f).Weak :=
  fun i x => w ((H.functor i).obj x)

/-- Comparison with reflection. -/
structure ReflectionLaw (r : PreservesCuts R) where
  compareReflection (X : SplitDiagram J DGCat) (i) :
    (reflected _).obj ((H.pathDiagramFamily X).obj i) ⟶ (H.pathDiagramFamily (r.oppositePull.obj X)).obj i
  vertical : ∀ {X Y : SplitDiagram J DGCat} (f : X ⟶ Y) i x,
    (compareReflection X i).app x ≫ DGCat.opp.map (f.app (R.obj ((H.functor i).obj x))) =
      DGCat.opp.map (f.app ((H.functor i).obj ((reverse _).obj x))) ≫
      (compareReflection Y i).app x
  horizontal : ∀ (X : SplitDiagram J DGCat) {i j} (f : D.Edge i j) x,
    (compareReflection X i).app x ≫ ((H.pathDiagramFamily (r.oppositePull.obj X)).map f).app x =
      DGCat.opp.map (((H.pathDiagramFamily X).map f).app ((reverse _).obj x)) ≫
      (compareReflection X j).app ((change (D.mapColors f)).obj x)

namespace ReflectionLaw

variable {H} {r : PreservesCuts R} (p : H.ReflectionLaw r)

def pairingDiagram (t : r.oppositePull.obj X ⟶ T) (s : X ⟶ T) :
    PairingDiagram (H.pathDiagramFamily X) (H.pathDiagramFamily T) where
  neg i := p.compareReflection X i ≫ ((H.preservesCuts i).pull DGCat).map t
  pos i := ((H.preservesCuts i).pull DGCat).map s
  natural {i j} f := ⟨fun x => (s.natural (H.active f x)).symm, fun x => by
    change ((p.compareReflection X i).app x ≫ t.app ((H.functor i).obj x)) ≫ T.map (H.active f x) =
      _
    erw [assoc, ← t.natural (H.active f x), ← assoc, horizontal, assoc]⟩

lemma pairingDiagram_square
    {t : r.oppositePull.obj X ⟶ T} {s : X ⟶ T}
    {t' : r.oppositePull.obj Y ⟶ U} {s' : Y ⟶ U}
    {f : X ⟶ Y} {g : T ⟶ U}
    (neg : t ≫ g = r.oppositePull.map f ≫ t')
    (pos : s ≫ g = f ≫ s') :
    (p.pairingDiagram t s).Square (p.pairingDiagram t' s') (H.pathDiagramFamilyMap f)
      (H.pathDiagramFamilyMap g) := by
  refine ⟨fun i => ⟨fun x => congrArg (fun z => SplitDiagram.Hom.app z ((H.functor i).obj x))
    pos, fun x => ?_⟩⟩
  have h : t.app ((H.functor i).obj x) ≫ g.app _ = DGCat.opp.map
      (f.app (R.obj ((H.functor i).obj x))) ≫ t'.app ((H.functor i).obj x) :=
    congrArg (fun z => SplitDiagram.Hom.app z ((H.functor i).obj x)) neg
  change ((p.compareReflection X i).app x ≫ _) ≫ _ = _
  erw [assoc, h, ← assoc, vertical, assoc]

end ReflectionLaw
end PathRealization

end

end OAI.Geometry.Skein.CupDescent

/-! Full family and horizontal coherence over surface placements. Mirror comparison via strict
square. Pulling back legs from `UnspacedBoundaries` is a special case. -/

namespace OAI.Geometry.Skein.CupDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
open OAI.CategoryTheory.DG.PathColor hiding Diagram

universe u
variable {I : Type u} (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2)

def labelQuiver : ColorQuiver where
  Index := I
  Edge i j := Manifold.Collars.OrientedEmbedding (Y i) (Y j)
  Colors i := SurfacePoints h (Y i)
  mapColors f := pushLabel f

def boundaryDegree : DegreeFunction (labelQuiver h Y) where
  fn _ := EnhancedSewing.positiveCount
  eq f _ := (positive_pushLabel f _).symm

def pathEmbeddingFamily : PathRealization (labelQuiver h Y) (UnspacedLabels h Y) where
  functor := pathEmbedding h Y
  preservesCuts := pathEmbeddingS h Y
  transport f := Functor.whiskerRight (LabeledBoundary.push h Y f) (includeConstant h Y)
  active f x := (includeConstantS h Y).active (LabeledBoundary.push_active f x)

/-- Reflection on `UnspacedLabels`. -/
abbrev unspacedReflection := (unspacedLabelsRS h Y).oppositePull

private lemma map_congr {J : Type*} [Category* J] [HasProjections J]
    (X : SplitDiagram J DGCat) {a b : J} {f g : a ⟶ b} {hf : Active f} {hg : Active g}
    (e : f = g) : X.map hf = X.map hg := by cases e; rfl

lemma pathEmbeddingFamily_reverse {i j} (f : (labelQuiver h Y).Edge i j) (x) :
    ((pathEmbeddingFamily h Y).transport f).app ((reverse _).obj x) =
      (reflectUnspaced h Y).map (((pathEmbeddingFamily h Y).transport f).app x) := by
  have e :=
    CategoryTheory.Functor.congr_hom (includeConstantR h Y) ((LabeledBoundary.push h Y f).app x)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at e
  exact (congrArg (includeConstant h Y).map (LabeledBoundary.push_reverse f x)).trans e

def reflectionCompatibility : (pathEmbeddingFamily h Y).ReflectionLaw (unspacedLabelsRS h Y) where
  compareReflection X i := SplitDiagram.castHom (PreservesCuts.oppositePull_comm _ (unspacedLabelsRS h Y)
    (pathEmbeddingS h Y i) (pathEmbeddingR h Y i) X)
  vertical _ _ _ := rfl
  horizontal X _ _ f x := by
    change DGCat.opp.map (X.map ((unspacedLabelsRS h Y).active
          ((pathEmbeddingFamily h Y).active f x))) =
      DGCat.opp.map (X.map ((pathEmbeddingFamily h Y).active f ((reverse _).obj x)))
    exact congrArg DGCat.opp.map (map_congr X (pathEmbeddingFamily_reverse h Y f x).symm)

abbrev unspacedLabelsPairingDiagram
    {X T : SplitDiagram (UnspacedLabels h Y) DGCat}
    (t : (unspacedReflection h Y).obj X ⟶ T) (s : X ⟶ T) :=
  (reflectionCompatibility h Y).pairingDiagram t s

def stageLeg {X T : SplitDiagram (UnspacedBoundaries h Y) DGCat}
    (t : (leadRS h Y .unspaced).oppositePull.obj X ⟶ T) :
    (unspacedReflection h Y).obj ((realizeUnspacedS h Y).pullObj X) ⟶
      (realizeUnspacedS h Y).pullObj T :=
  SplitDiagram.castHom (PreservesCuts.oppositePull_comm _ _ _ (realizeUnspacedR h Y) X) ≫
    ((realizeUnspacedS h Y).pull DGCat).map t

abbrev stagePairingDiagram
    {X T : SplitDiagram (UnspacedBoundaries h Y) DGCat}
    (t : (leadRS h Y .unspaced).oppositePull.obj X ⟶ T) (s : X ⟶ T) :=
  unspacedLabelsPairingDiagram h Y (stageLeg h Y t) (((realizeUnspacedS h Y).pull DGCat).map s)

end

end OAI.Geometry.Skein.CupDescent
