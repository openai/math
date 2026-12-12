import OAI.Geometry.ExoticSphere.MeridianTrace.ProductSheets
import OAI.Geometry.ExoticSphere.MeridianTrace.TraceInvariance

/-!
Cutting the meridian gives two insertion maps and a cyclic presentation of the actions, gluing and
product sheets.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace MeridianTrace

open _root_.CategoryTheory Category Functor
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.Seam OAI.CategoryTheory.DG.DGCat MonoidalCategory

section
open OAI.CategoryTheory.DG.Seam.Color

variable {s : Seam.{0}} (F : SplitDiagram (TermContext s.Color) DGCat)

structure InsertionPair (p q : s.Node)
    (x : (F.obj ctx⟦bimodule p p⟧).Obj) (y : (F.obj ctx⟦bimodule q q⟧).Obj) where
  insertSourceBimodule : F.obj ctx⟦arrow p q⟧ ⟶ F.obj ctx⟦arrow p q, bimodule p p⟧
  insertTargetBimodule : F.obj ctx⟦arrow p q⟧ ⟶ F.obj ctx⟦arrow p q, bimodule q q⟧

  insertSourceBimodule_split : insertSourceBimodule ≫ F.splitPartition (.first _ _) = DGCat.rightPt _ x
  insertTargetBimodule_split : insertTargetBimodule ≫ F.splitPartition (.first _ _) = DGCat.rightPt _ y

variable {F} {p q : s.Node} {Z : DGCat}

def InsertionPair.gluedHom {x y} (k : InsertionPair F p q x y) : BarGluing.GluedHom F p q :=
  ⟨x, y, k.insertSourceBimodule, k.insertTargetBimodule, k.insertSourceBimodule_split, k.insertTargetBimodule_split⟩

def instrument (k : BarGluing.GluedHom F p q) (I : Type)
    (a : I → (F.obj ctx⟦arrow p q⟧).Obj)
    (hit : ∀ i, (F.obj ctx⟦bimodule p q⟧).bundled.cohomology
      (k.rightAction.obj (a i)) (k.leftAction.obj (a i))) :
    MarkedArrowPair I where
  source := F.obj ctx⟦arrow p q⟧
  target := F.obj ctx⟦bimodule p q⟧
  first := k.rightAction
  second := k.leftAction
  object := a
  classAt := hit

def RepresentsClass (t : F.barDiagram ⟶ (Functor.const _).obj Z)
    (k : BarGluing.GluedHom F p q)
    (a : (F.obj ctx⟦arrow p q⟧).Obj)
    (hit : (F.obj ctx⟦bimodule p q⟧).bundled.cohomology
      (k.rightAction.obj a) (k.leftAction.obj a))
    (sheet : Morita.Cohomology (k.joinedHom t)) : Prop :=
  ∃ u : k.SpanFactorization, ∃ v : k.TraceFactorization,
    BarGluing.GluedHom.FromGenerator u v ∧ v.a = a ∧
    HEq (Grassmann.coeff ∅ v.crossing) hit ∧
    Grassmann.coeff ∅ (u.enter t) = sheet

end

open Skein Skein.TangleCategory Skein.SignedDisk Skein.EnhancedSewing

structure CyclicPresentation where
  indexing : Seam.{0}
  diagram : SplitDiagram (TermContext indexing.Color) DGCat
  segal : diagram.Segal
  rigid : diagram.Rigid
  target : DGCat
  cocone : diagram.barDiagram ⟶ (Functor.const _).obj target
  colim : IsHocolim (ho cocone)
  node (p : OrderedConfig) : indexing.Node
  markedArrow {p q : OrderedConfig} (a : DiskTangle p q) : NullaryArrow (node p) (node q)
  throughObject (p : OrderedConfig) : (diagram.obj ctx⟦Color.bimodule (node p) (node p)⟧).Obj
  insertionPair (p q : OrderedConfig) : InsertionPair diagram (node p) (node q) (throughObject p) (throughObject q)

namespace CyclicPresentation

variable (w : CyclicPresentation)

abbrev action (p q : OrderedConfig) := w.diagram.seamAction.arrowCat (w.node p) (w.node q)

abbrev morphismCategory (p q : OrderedConfig) :=
  w.diagram.obj ctx⟦Seam.Color.bimodule (w.node p) (w.node q)⟧

abbrev markedObject (p : OrderedConfig) : w.target.Obj :=
  (SplitDiagram.leg w.cocone (w.node p)).obj (w.throughObject p)

abbrev pin (p q : OrderedConfig) (a : DiskTangle p q) : (w.action p q).Obj :=
  w.diagram.seamAction.generator (w.markedArrow a)

abbrev gluedHom (p q : OrderedConfig) := (w.insertionPair p q).gluedHom

structure RealizesActions (T : TangleOperations) (P : TangleCategories) where
  place (p q : OrderedConfig) :
    Morita.QuasiFunctor (P.cell p.config q.config) (w.action p q).bundled.underlying (w.pin p q)
  ff (p q : OrderedConfig) : (place p q).FullyFaithful
  gen (p q : OrderedConfig) : (w.action p q).bundled.Generates (w.pin p q)
  unit (p : OrderedConfig) : (w.action p p).bundled.Isomorphic
    (w.diagram.seamAction.generator (.unit (w.node p))) (w.pin p p (T.unit p.config))
  composite_iso_stack {p q r : OrderedConfig} (a : DiskTangle p q) (b : DiskTangle q r) :
    (w.action p r).bundled.Isomorphic
      (w.diagram.seamAction.composite (w.markedArrow a) (w.markedArrow b))
      (w.pin p r ((T.stack ..).obj a b))

/-- Comparison with spatial join. -/
structure RealizesJoin (R : PhasedCategories) where
  link : Morita.QuasiFunctor
    ((R.C (meridianObject Manifold.Collars.planeDisk)).restrict (fun p : OrderedConfig => meridianWire p.config)) w.target.bundled.underlying w.markedObject
  ff : link.FullyFaithful

variable {K : BallOperations} {R : PhasedCategories}

structure RealizesSheets (r : FilmEvaluation K R) (b : w.RealizesJoin R) where
  hit {p q : OrderedConfig} (a : DiskTangle p q) : (w.morphismCategory p q).bundled.cohomology
    ((w.gluedHom p q).rightAction.obj (w.pin p q a)) ((w.gluedHom p q).leftAction.obj (w.pin p q a))
  equivalentToTrivial (p q : OrderedConfig) : (instrument (w.gluedHom p q) (DiskTangle p q) (w.pin p q) hit).EquivalentToTrivial
  representsClass {p q : OrderedConfig} (a : DiskTangle p q) :
    RepresentsClass w.cocone (w.gluedHom p q) (w.pin p q a) (hit a)
      (b.link.mapCohomology (i := p) (i' := q) (sheetValue r a))

end CyclicPresentation

variable {K : BallOperations} {R : PhasedCategories}

structure MeridianModel (T : TangleOperations) (P : TangleCategories) (r : FilmEvaluation K R) where
  cyclicPresentation : CyclicPresentation
  realizesActions : cyclicPresentation.RealizesActions T P
  bound : cyclicPresentation.RealizesJoin R
  realizesSheets : cyclicPresentation.RealizesSheets r bound

end MeridianTrace

end

end OAI.Geometry.ExoticSphere
