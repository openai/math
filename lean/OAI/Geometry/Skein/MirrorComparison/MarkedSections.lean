import OAI.CategoryTheory.DG.DiagonalKernel
import OAI.CategoryTheory.DG.DiagramDecomposition
import OAI.CategoryTheory.DG.MarkedSections
import OAI.Geometry.Skein.DualityTests
import OAI.Geometry.Skein.ReflectedComposition.Doubling

/-!
A pair of aligned labels determines the two restrictions of a marked section.
-/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}

variable {m : Mode}
open ReflectedComposition

abbrev paired (B : SplitDiagram (BoundaryIndex h Y m) DGCat) :=
  (doubleFunctor_preservesSlots h Y m).pullObj B

abbrev reversedDiagram (B : SplitDiagram (BoundaryIndex h Y m) DGCat) :=
  (leadRS h Y m).pullObj B

section
variable {J : Type*} [Category* J] [HasProjections J]
  {A B A' B' : SplitDiagram J DGCat}

abbrev tensorDiagram (A B : SplitDiagram J DGCat) :=
  (A.zip B).directPost (tensor DGCat)

def tensorDiagramMap (f : A ⟶ A') (g : B ⟶ B') : tensorDiagram A B ⟶ tensorDiagram A' B' where
  app x := f.app x ⊗ₘ g.app x
  natural hf := ((SplitDiagram.post J (tensor DGCat)).map (f.zip g)).natural hf
  unit b := ((SplitDiagram.post J (tensor DGCat)).map (f.zip g)).unit b
  split c := ((SplitDiagram.post J (tensor DGCat)).map (f.zip g)).split c

end

def splitPair (B : SplitDiagram (BoundaryIndex h Y m) DGCat) :
    MirrorComparison.paired B ⟶ tensorDiagram B (reversedDiagram B) where
  app x := B.split (sides x)
  natural hf := B.natural _ _ ((doubleFunctor_preservesSlots ..).active hf)
    hf ((leadRS ..).active hf) (positiveProjection.naturality _) (negativeProjection.naturality _)
  unit b := B.split_units _ ((doubleFunctor_preservesSlots ..).blank _ b) b ((leadRS ..).blank _ b)
  split c := B.grid _ c ((leadRS ..).cuts c) ((doubleFunctor_preservesSlots ..).cuts c) _ _
    (positiveProjection.naturality _).symm (positiveProjection.naturality _).symm
    (negativeProjection.naturality _).symm (negativeProjection.naturality _).symm

namespace ComparisonSpan

variable {W : FramedDiagram h Y} (t : ComparisonSpan W)

def pairedForgetMap : MirrorComparison.paired t.B ⟶ below.obj (MirrorComparison.paired t.E) :=
  ((doubleFunctor_preservesSlots h Y .spaced).pull DGCat).map t.forgetMap ≫
    SplitDiagram.castHom (PreservesCuts.pullObj_eq_of
      ((doubleFunctor_preservesSlots ..).comp (eraseSpacingS ..)) ((eraseSpacingS ..).comp
          (doubleFunctor_preservesSlots ..))
      (forgetHeightsDoubleFunctor h Y) t.E)

def reversedDiagramForgetMap : reversedDiagram t.B ⟶ below.obj (reversedDiagram t.E) :=
  ((leadRS h Y .spaced).pull DGCat).map t.forgetMap ≫
    SplitDiagram.castHom (PreservesCuts.pullObj_eq_of
      ((leadRS ..).comp (eraseSpacingS ..)) ((eraseSpacingS ..).comp (leadRS ..))
      (eraseSpacingR h Y) t.E)

lemma pairedForgetMap_app (x) :
    t.pairedForgetMap.app x = t.forgetMap.app ((doubleFunctor h Y .spaced).obj x) := rfl

private lemma eq_split {J : Type*} [Category* J] [HasProjections J]
    (A : SplitDiagram J DGCat)
    {x a b : J} {p p' : x ⟶ a} {q q' : x ⟶ b} (c : Cuts p q)
    (c' : Cuts p' q') (l : p = p') (r : q = q') :
    A.split c = A.split c' := by cases l; cases r; rfl

lemma pairedForgetMap_splitPair :
    t.pairedForgetMap ≫ below.map (splitPair _) =
      splitPair _ ≫ tensorDiagramMap t.forgetMap t.reversedDiagramForgetMap := by
  refine SplitDiagram.Hom.ext (funext fun x => ?_)
  exact (congrArg (t.pairedForgetMap.app x ≫ ·) (eq_split t.E (sides _)
    ((eraseSpacingS ..).cuts (sides x)) (forgetHeights_positiveProjection _).symm (forgetHeights_negativeProjection _).symm)).trans
      (t.forgetMap.split (sides x))

end ComparisonSpan

section Obj
variable {J : Type*} [Category* J] [HasProjections J]
  {A B C : SplitDiagram J DGCat}

structure ObjectMap (A B : SplitDiagram J DGCat) where
  obj {x : J} : (A.obj x).Obj → (B.obj x).Obj
  map {x y : J} {f : x ⟶ y} (hf : Active f) (a) :
    obj ((A.map hf).obj a) = (B.map hf).obj (obj a)
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (d) :
    (B.split c).obj (obj d) =
      (obj ((A.split c).obj d).1, obj ((A.split c).obj d).2)

namespace ObjectMap

abbrev hom (f : A ⟶ B) : ObjectMap A B where
  obj {x} := (f.app x).obj
  map hf a := DGCat.obj_congr (f.natural hf) a
  split c d := DGCat.obj_congr (f.split c) d

abbrev comp (f : ObjectMap A B) (g : ObjectMap B C) : ObjectMap A C where
  obj a := g.obj (f.obj a)
  map hf a := by rw [f.map,g.map]
  split c d := by rw [g.split,f.split]

def equalizer (f g : ObjectMap A B) : Marking A where
  accepts d := f.obj d = g.obj d
  map hf d l := by rw [f.map,g.map,l]
  fst c d l :=
    congrArg Prod.fst ((f.split c d).symm.trans ((congrArg (B.split c).obj l).trans (g.split c d)))
  snd c d l :=
    congrArg Prod.snd ((f.split c d).symm.trans ((congrArg (B.split c).obj l).trans (g.split c d)))

abbrev fst : ObjectMap (tensorDiagram A B) A where
  obj d := d.1
  map _ _ := rfl
  split _ _ := rfl

abbrev snd : ObjectMap (tensorDiagram A B) B where
  obj d := d.2
  map _ _ := rfl
  split _ _ := rfl

end ObjectMap
end Obj

def positive (B : SplitDiagram (BoundaryIndex h Y m) DGCat) :
    ObjectMap (MirrorComparison.paired B) B :=
  (ObjectMap.hom (splitPair B)).comp ObjectMap.fst

def negative (B : SplitDiagram (BoundaryIndex h Y m) DGCat) :
    ObjectMap (MirrorComparison.paired B) (reversedDiagram B) :=
  (ObjectMap.hom (splitPair B)).comp ObjectMap.snd

def dualObjectMap (B : FramedDiagram h Y) :
    ObjectMap (MirrorComparison.paired B) (reverseFramed.obj B) where
  obj := (MirrorComparison.negative B).obj
  map := (MirrorComparison.negative B).map
  split := (MirrorComparison.negative B).split

namespace ComparisonSpan
variable {W : FramedDiagram h Y} (t : ComparisonSpan W)

abbrev plus : ObjectMap (MirrorComparison.paired t.B) W :=
  (positive t.B).comp (.hom t.main)

abbrev minus (g : W ≅ reverseFramed.obj W) : ObjectMap (MirrorComparison.paired t.B) W :=
  (dualObjectMap t.B).comp (.hom (t.i g))

def alignedObjects (g : W ≅ reverseFramed.obj W) : Marking (MirrorComparison.paired t.B) :=
  ObjectMap.equalizer (t.minus g) t.plus

end ComparisonSpan

end

end OAI.Geometry.Skein.MirrorComparison

/-! Aligned is a condition only on the image under main. At singletons it is exactly
`MirrorPair`. The splits of the named stage have bijective object maps, so one can always
choose paired labels specifying both ends in W. -/

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}

variable {F : GlobalDiagram h} (r : Mirror F) (t : ComparisonSpan (framedDiagram Y F))

private lemma hint (x : Generation.CylinderTerms h Y P) (k : x.obj.Pos)
    (n : ObjectTuple ((IndexedBoundary.directOperationFunctor h Y).obj (includeFiber.obj x))) :
    actOnObjects ((IndexedBoundary.directOperationFunctor h Y).map
        (includeFiber.map (Generation.cut x k))) n (0 : Fin 1) =
      n k :=
  congrArg (fun t => Operation.evaluate t (fun j => (n j).pull (𝟙 P)))
    (Composition.operation_var (Generation.inputs x) k)

section
variable (a : MirrorComparison.Color h Y P) (d : ((singletonTest a).evalDiagram t.B).src.Obj)

abbrev ComparisonSpan.back :
    ObjectMap (MirrorComparison.paired t.B) (reversedDiagram (framedDiagram Y F)) :=
  (MirrorComparison.negative t.B).comp (.hom (((leadRS ..).pull DGCat).map t.main))

abbrev positiveSingleton := t.plus.obj (x := MirrorComparison.singleton a) d

abbrev negativeSingleton := t.back.obj (x := MirrorComparison.singleton a) d

lemma singletonNames :
    (positiveSingleton t a d (0 : Fin 1), negativeSingleton t a d (0 : Fin 1)) =
      (pairImage a t.main d (1 : Fin 2), pairImage a t.main d (0 : Fin 2)) := by
  have pr := DGCat.obj_congr (t.main.split (firstProjection_cuts a)) d
  refine ((congrArg (fun q => (q.1 (0 : Fin 1), q.2 (0 : Fin 1))) pr).symm).trans ?_
  exact Prod.ext
    (hint (Generation.pair Y a.i a.x.rev a.x) (1 : Fin 2) _)
    (hint (Generation.pair Y a.i a.x.rev a.x) (0 : Fin 2) _)

lemma plus_singleton (p : P) :
    (positiveSingleton t a d (0 : Fin 1)).get p = firstValue a t.main d p :=
  congrArg (fun n => (Prod.fst n).get p) (singletonNames t a d)

lemma back_singleton (p : P) :
    (negativeSingleton t a d (0 : Fin 1)).get p = secondValue a t.main d p :=
  congrArg (fun n => (Prod.snd n).get p) (singletonNames t a d)

private lemma paired_mirrorIso :
    ((mirrorIso Y r).hom.app (MirrorComparison.singleton a)).obj
        ((t.minus (mirrorIso Y r)).obj (x := MirrorComparison.singleton a) d) =
      negativeSingleton t a d :=
  congrArg (fun f => (f.app (MirrorComparison.singleton a)).obj (negativeSingleton t a d))
    (mirrorIso Y r).inv_hom_id

lemma minus_singleton (p : P) :
    ((t.minus (mirrorIso Y r)).obj (x := MirrorComparison.singleton a) d (0 : Fin 1)).get p =
      (secondValue a t.main d p).mirror := by
  rw [← back_singleton, ← paired_mirrorIso r, mirrorIso_play]
  exact (mirror_mirror _).symm

lemma alignedObjects_singleton_iff :
    (t.alignedObjects (mirrorIso Y r)).accepts (x := MirrorComparison.singleton a) d ↔
      MirrorPair a t.main d := by
  change (t.minus (mirrorIso Y r)).obj (x := MirrorComparison.singleton a) d =
    positiveSingleton t a d ↔ _
  constructor
  · intro u p
    rw [← plus_singleton, ← minus_singleton r, u]
  · intro k; funext i
    cases Subsingleton.elim (α := Fin 1) i 0
    refine ObjectFamily.ext (fun p => ?_)
    rw [plus_singleton, minus_singleton]
    exact k p

end

lemma choose_pair
    (s : ∀ x, Function.Surjective (t.main.app x).obj)
    {x : SpacedBoundaries h Y} (p : ((framedDiagram Y F).obj x).Obj)
    (n : ((reversedDiagram (framedDiagram Y F)).obj x).Obj) :
    ∃ d, t.plus.obj d = p ∧ t.back.obj d = n := by
  obtain ⟨z, w⟩ :=
    (actOnObjects_split ((contextProjection Y).cuts (ReflectedComposition.sides x))).surjective
      (p, n)
  obtain ⟨d, rfl⟩ := s _ z
  exact ⟨d, Prod.mk.inj ((DGCat.obj_congr (t.main.split (ReflectedComposition.sides x))
          d).symm.trans w)⟩

lemma choose_alignedObjects
    (s : ∀ x, Function.Surjective (t.main.app x).obj)
    {x : SpacedBoundaries h Y} (p : ((framedDiagram Y F).obj x).Obj) :
    ∃ d, t.plus.obj d = p ∧ (t.alignedObjects (mirrorIso Y r)).accepts d := by
  obtain ⟨d, hp, hn⟩ := choose_pair t s p (((mirrorIso Y r).hom.app x).obj p)
  refine ⟨d, hp, ?_⟩
  change ((mirrorIso Y r).inv.app x).obj (t.back.obj d) = t.plus.obj d
  rw [hp, hn]
  exact congrArg (fun f => (f.app x).obj p) (mirrorIso Y r).hom_inv_id

end

end OAI.Geometry.Skein.MirrorComparison

namespace OAI.Geometry.Skein.MirrorComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra Cylinder CupDescent
open OAI.CategoryTheory.DG.RepLift

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism}

open OAI.CategoryTheory.DG.TotalRepOver
attribute [local instance] DGCat.relativeDK

variable {A N : UnframedDiagram h Y} {B : FramedDiagram h Y}

/-- Joint leg on paired words. -/
abbrev mapPair (f : B ⟶ below.obj A) (g : reversedDiagram B ⟶ below.obj N) :
    MirrorComparison.paired B ⟶ below.obj (tensorDiagram A N) :=
  splitPair B ≫ tensorDiagramMap f g

abbrev kernelPair (G : KernelDiagram A N) (x : SpacedBoundaries h Y) : TotalKernel :=
  G.total.obj ((eraseSpacing h Y).obj x)

section
variable (G : KernelDiagram A N) (f : B ⟶ below.obj A)
    (g : reversedDiagram B ⟶ below.obj N)

abbrev reverseSide (x : SpacedBoundaries h Y)
    (d : ((MirrorComparison.paired B).obj x).Obj) :=
  (g.app x).obj ((MirrorComparison.negative B).obj d)

abbrev frontSide (x : SpacedBoundaries h Y)
    (d : ((MirrorComparison.paired B).obj x).Obj) :=
  (f.app x).obj ((positive B).obj d)

abbrev restrictedPair (x : SpacedBoundaries h Y) : DGModule ((MirrorComparison.paired B).obj x) :=
  DGModule.restrict ((mapPair f g).app x) (kernelPair G x).kernel

end

structure MarkedSection (s : Marking (MirrorComparison.paired B)) (G : KernelDiagram A N)
    (f : B ⟶ below.obj A) (g : reversedDiagram B ⟶ below.obj N) where
  get {x : SpacedBoundaries h Y} (d : ((MirrorComparison.paired B).obj x).Obj) (l : s.accepts d) :
    (kernelPair G x).EnvelopeFiberH (frontSide f x d) (reverseSide g x d)
  map {x y} {i : x ⟶ y} (hi : Active i) d l :
    HEq (TotalKernel.mapEnvelopeH (G.total.map ((eraseSpacingS ..).active hi)) (get d l))
      (get _ (s.map hi l))
  unit {x} (u : IsEmpty (Slot x)) d l :
    HEq (TotalKernel.mapEnvelopeH (G.total.unit ((eraseSpacingS ..).blank x u)).hom (get d l))
      GrassmannH.unitVec
  split {x a b} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) d l :
    HEq (TotalKernel.mapEnvelopeH (G.total.split ((eraseSpacingS ..).cuts c)) (get d l))
      (TotalKernel.tensorFiberH (get _ (s.fst c l)) (get _ (s.snd c l)))

namespace CommonTarget

variable {W : FramedDiagram h Y} {t : ComparisonSpan W} (k : CommonTarget t)

/-- Re-oriented negative leg. -/
abbrev turned : reversedDiagram t.B ⟶ below.obj k.T.opp :=
  k.left.transposeOpp'

end CommonTarget

variable [CylinderReparam.IntervalOperations] {F : GlobalDiagram h} {r : Mirror F}
  {t : ComparisonSpan (framedDiagram Y F)}

def MarkedSection.CompatibleWithComparison {G : KernelDiagram A N} {f : t.B ⟶ below.obj A}
    {g : reversedDiagram t.B ⟶ below.obj N}
    (m : MirrorComparison.MarkedSection (t.alignedObjects (mirrorIso Y r)) G f g)
      (e : CupCap.CupSystem r) : Prop :=
  ∀ {P} (a : MirrorComparison.Color h Y P),
    ∃ u : DerivedHom (((singletonTest a).evalDiagram t.B).shiftedRepresentable (weight a))
      (restrictedPair G f g (MirrorComparison.singleton a)),
      IsIso u ∧ ∀ d l w, RepresentsCup a t.main d e w →
        DerivedHom.mapModuleH u (PointedTarget.shiftClass _ _ w) =
          m.get (x := MirrorComparison.singleton a) d l

abbrev CommonTarget.ComparisonSection (k : CommonTarget t) (r : Mirror F) :=
  MirrorComparison.MarkedSection (t.alignedObjects (mirrorIso Y r)) k.T.diagonal k.right k.turned

def EvaluatesMarks {k : CommonTarget t} (m : k.ComparisonSection r)
    (l : k.Link (mirrorIso Y r))
    (h0 : DiskDescent.AgreesOnDisks (k.envelopingDiagram l)) : Prop :=
  ∀ {P} (a : MirrorComparison.Color h Y P) d u,
    (CompatibleComparison.RepresentsRelatedIso a ⟨k, l, h0⟩ d)
      (m.get (x := MirrorComparison.singleton a) d u)

def CompatibleWithCuts (G : KernelDiagram A N) :=
  ∀ {x a b} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q), FiberQuasi (G.total.split c)

structure MarkingCriterion (e : CupCap.CupSystem r) (t : ComparisonSpan (framedDiagram Y F)) :
    Prop where
  birepresentable_total (G : KernelDiagram t.E (reversedDiagram t.E))
      (m : MirrorComparison.MarkedSection (t.alignedObjects (mirrorIso Y r)) G t.forgetMap t.reversedDiagramForgetMap) :
    CompatibleWithCuts G → m.CompatibleWithComparison e → TotalKernel.BirepresentableDiagram G.total
  read (k : CommonTarget t) (m : k.ComparisonSection r) :
    CompatibleWithCuts k.T.diagonal → MarkedSection.CompatibleWithComparison m e → ∃ l h0, EvaluatesMarks m l h0

end

end OAI.Geometry.Skein.MirrorComparison
