import OAI.Geometry.Skein.Cylinder.PositiveSites
import OAI.Geometry.Skein.CylinderFamilies
import OAI.Geometry.Skein.PairingDiagrams
import OAI.Geometry.Skein.PieceReversal

/-!
Equivalences of surfaces allow the pairing diagram to be restricted to a representative family.
-/

namespace OAI.Geometry.Skein.PairingDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG CupDescent
open EnhancedSewing PhasedTangle Collar SeamAction Cylinder

def ofPairingDiagram {D : ColorQuiver} {X T : PathDiagramFamily D} (B : PairingDiagram X T)
    (c : DegreeFunction D) :
    ActionDiagram D where
  degree := c
  pairedDiagram := X
  actionDiagram := T.positiveAlgebra
  pairedAction i := ⟨(PathColor.plus _).morphism (B.pos i), PathColor.opComparison (B.neg i)⟩
  commutes e := ⟨(B.natural e).positive, (B.natural e).negative⟩

variable (h : PhaseMode)

structure SurfaceMap (Y Y' : Manifold.Collars.OrientedManifold 2) where
  k : Manifold.Collars.OrientedEmbedding Y Y'
  j : SurfacePoints h Y → SurfacePoints h Y'
  via : PushesMarkings k id id j

def surfaceIndex : ColorQuiver where
  Index := Manifold.Collars.OrientedManifold 2
  Colors := SurfacePoints h
  Edge := SurfaceMap h
  mapColors e := e.j

def grading : DegreeFunction (surfaceIndex h) where
  fn _ := EnhancedSewing.positiveCount
  eq e x := (positive_pushLabel e.k x).symm.trans
    (congrArg EnhancedSewing.positiveCount (pushesMarking_iff.mp (e.via x)).symm)

variable {h}

def surfaceDiagram (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    PathDiagramFamily (surfaceIndex h) where
  obj _ := actionDiagram id E
  map e := e.via.move E

variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

def comparison (t : Reflection E) : PairingDiagram (surfaceDiagram E) (surfaceDiagram E) where
  pos _ := 𝟙 _
  neg _ := actionDiagramNegative id t
  natural e := ⟨fun _ => rfl, actionDiagramNegative_natural t e.via⟩

def comparisonDiagram (t : Reflection E) : ActionDiagram (surfaceIndex h) :=
  ofPairingDiagram (comparison t) (grading h)

end

end OAI.Geometry.Skein.PairingDescent

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SeamAction
  OAI.Geometry.Skein.Cylinder OAI.CategoryTheory.DG
open _root_.CategoryTheory
open Function

namespace CategoryTheory.DG.PathColor.DiagramMap.Same

variable {V W : Type} {i j k : V → W} {X : PathColor.Diagram V} {Y : PathColor.Diagram W}
    {a : DiagramMap i X Y} {b : DiagramMap j X Y} {c : DiagramMap k X Y}

lemma trans (e : a.Same b) (d : b.Same c) : a.Same c := by cases e; exact d

lemma symm (e : a.Same b) : b.Same a := by cases e; exact .refl

end CategoryTheory.DG.PathColor.DiagramMap.Same

/-- Placement equivalence. -/
structure Geometry.Skein.PairingDescent.SurfaceEquiv
    (Y Z : Geometry.Manifold.Collars.OrientedManifold 2) where
  send : Geometry.Manifold.Collars.OrientedEmbedding Y Z
  back : Geometry.Manifold.Collars.OrientedEmbedding Z Y
  left : LeftInverse back.f send.f
  right : RightInverse back.f send.f

namespace Geometry.Skein.PairingDescent

variable {h : PhaseMode} {X Y Z : Manifold.Collars.OrientedManifold 2}

def SurfaceEquiv.ofCodeEq (e : Manifold.Collars.ManifoldCodes.manifoldCode Y =
      Manifold.Collars.ManifoldCodes.manifoldCode Z) :
    SurfaceEquiv Y Z where
  send := ⟨Manifold.Collars.ManifoldCodes.equivOfCodeEq e, Manifold.Collars.ManifoldCodes.pos e, (Manifold.Collars.ManifoldCodes.equivOfCodeEq e).injective⟩
  back := ⟨(Manifold.Collars.ManifoldCodes.equivOfCodeEq e).symm,
    (Manifold.Collars.ManifoldCodes.pos e).inverse (Manifold.Collars.ManifoldCodes.equivOfCodeEq e).left_inv (Manifold.Collars.ManifoldCodes.equivOfCodeEq e).surjective,
    (Manifold.Collars.ManifoldCodes.equivOfCodeEq e).symm.injective⟩
  left := (Manifold.Collars.ManifoldCodes.equivOfCodeEq e).left_inv
  right := (Manifold.Collars.ManifoldCodes.equivOfCodeEq e).right_inv

def inducedMap (h : PhaseMode) (g : Manifold.Collars.OrientedEmbedding X Y) : SurfaceMap h X Y where
  k := g
  j := pushLabel g
  via _ := pushesMarking_iff.mpr rfl

private lemma spur {f g : Manifold.Collars.OrientedEmbedding X Y} (e : f.f = g.f) : f = g := by
  cases f; cases g; cases e; rfl

namespace SurfaceMap

def seq (f : SurfaceMap h X Y) (g : SurfaceMap h Y Z) : SurfaceMap h X Z where
  k := f.k.comp g.k
  j := g.j ∘ f.j
  via := f.via.thenP g.via

lemma ext_k {f g : SurfaceMap h X Y} (e : f.k.f = g.k.f) : f = g := by
  rcases f with ⟨f, j, a⟩
  rcases g with ⟨g, l, b⟩
  obtain rfl : f = g := spur e
  obtain rfl : j = l :=
    funext (fun x => (pushesMarking_iff.mp (a x)).trans (pushesMarking_iff.mp (b x)).symm)
  rfl

variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

lemma move_seq (f : SurfaceMap h X Y) (g : SurfaceMap h Y Z) :
    ((f.via.move E).comp (g.via.move E)).Same ((f.seq g).via.move E) :=
  .of_eq (PathColor.DiagramMap.ext (funext (fun x => (f.via.move_thenP g.via E x).symm)))

lemma move_square {W : Manifold.Collars.OrientedManifold 2}
    (f : SurfaceMap h X Y) (g : SurfaceMap h Y Z) (a : SurfaceMap h X W) (b : SurfaceMap h W Z)
    (e : (f.seq g).k.f = (a.seq b).k.f) :
    ((f.via.move E).comp (g.via.move E)).Same
      ((a.via.move E).comp (b.via.move E)) := by
  refine (move_seq E f g).trans (.trans ?_ (move_seq E a b).symm)
  rw [ext_k e]; exact .refl

end SurfaceMap

namespace SurfaceEquiv

variable (X : SurfaceEquiv Y Z)

private lemma routed_back {p : SurfacePoints h Y} {q : SurfacePoints h Z}
    (t : PushesMarking X.send p q) : PushesMarking X.back q p := by
  have a := (inducedMap h X.back).via q
  change PushesMarking X.back q (pushLabel X.back q) at a
  have b := t.thenP a
  rw [show X.send.comp X.back = Manifold.Collars.OrientedEmbedding.refl _ from spur
      (funext X.left)] at b
  rw [pushesMarking_iff, pushesMarking_iff.mp b, ← pushesMarking_iff]
  exact .refl p

lemma twoWay {p q : SurfacePoints h Y} {p' q' : SurfacePoints h Z}
    (l : PushesMarking X.send p p') (r : PushesMarking X.send q q') :
    (cylinderRoute l r).Invertible :=
  ⟨cylinderRoute (X.routed_back l) (X.routed_back r),
    UnaryEmbedding.ext (funext (fun _ => Prod.ext (X.left _) rfl)),
    UnaryEmbedding.ext (funext (fun _ => Prod.ext (X.right _) rfl))⟩

lemma iso (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (u) :
    IsIso (((inducedMap h X.send).via.move E).app u) := by
  have e : IsIso ((markingTransformation (inducedMap h X.send).via).app u) := by
    rw [markingTransformation_app]
    exact UnaryTerm.iso_packedMap _ (fun _ => (X.twoWay _ _).pin)
  exact (E.activeCat.mapIso (ActiveCat.ofIso (x := ⟨_⟩) (y := ⟨_⟩)
        (asIso ((markingTransformation (inducedMap h X.send).via).app u)))).isIso_hom

end SurfaceEquiv
end Geometry.Skein.PairingDescent

end

end OAI
