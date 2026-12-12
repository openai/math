import OAI.CategoryTheory.DG.CenteredLifts
import OAI.Geometry.Skein.CupTransport.DoubledPaths
import OAI.Geometry.Skein.GradedMarkings

/-!
A shift of grading transports families of algebra representations and their comparison maps. The
shifted comparisons preserve quasi-isomorphisms.
-/

namespace OAI.Geometry.Skein.CupTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.RepLift
  OAI.CategoryTheory.DG.CenteredDiagram
open EnhancedSewing PhasedTangle CupDescent ReflectedComposition Cylinder MirrorComparison

variable {I : Type} {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

section
variable {D : ColorQuiver}

structure DiagramFamily (D : ColorQuiver) (J : Type) [SmallCategory J] [HasProjections J] where
  familyDiagram (i) : AlgebraDiagram.Indexing (D.Colors i) J
  link {i j} (f : D.Edge i j) :
    AlgebraDiagram.Indexing.Map (D.mapColors f) (familyDiagram i) (familyDiagram j)

namespace DiagramFamily
variable {J J' : Type} [SmallCategory J] [HasProjections J] [SmallCategory J'] [HasProjections J']
variable {A B : SplitDiagram J DGCat}

def into (s : DiagramFamily D J) {F : J ⥤ J'} (h : PreservesCuts F) : DiagramFamily D J' where
  familyDiagram i := (s.familyDiagram i).into h
  link f := (s.link f).into h

variable (s : DiagramFamily D J)

def algebras (A : SplitDiagram J DGCat) : AlgebraFamily D where
  obj i := (s.familyDiagram i).realize A
  map f := (s.link f).realize A

def algebrasMap (f : A ⟶ B) : (s.algebras A).Hom (s.algebras B) where
  app i := (s.familyDiagram i).morphism f
  natural e := .of_eq (AlgebraDiagram.Map.ext (funext fun x => f.natural ((s.link e).active x)))

def representation (P : RepLift.SplitLift A) : AlgebraRepFamily (s.algebras A) where
  obj i := ((s.familyDiagram i).realize P.total).algebraRep
  map f := ((s.link f).realize P.total).algebraRep

def representationMap {P : RepLift.SplitLift A} {Q : RepLift.SplitLift B} {f : A ⟶ B}
    (g : P.Hom Q f) :
    AlgebraRepFamily.Map (s.algebrasMap f) (s.representation P) (s.representation Q) where
  app i := ((s.familyDiagram i).morphism g.total).algebraRep
  natural e := AlgebraRep.Map.Agree.same
    (fun x => g.total.natural ((s.link e).active x))

structure Move (t : DiagramFamily D J) where
  atRow (i) : AlgebraDiagram.Indexing.Map id (s.familyDiagram i) (t.familyDiagram i)
  «over» {i j} (f : D.Edge i j) (x) :
    (s.link f).app x ≫ (atRow j).app (x.relabel (D.mapColors f)) =
      (atRow i).app x ≫ (t.link f).app x

variable {s} {t : DiagramFamily D J}

namespace Move
variable (m : Move s t)

private lemma naturality_on_edges {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C]
    (P : SplitDiagram J C) {i j} (f : D.Edge i j) (x) :
    P.map ((s.link f).active x) ≫ P.map ((m.atRow j).active (x.relabel (D.mapColors f))) =
      P.map ((m.atRow i).active x) ≫ P.map ((t.link f).active x) :=
  (P.map_comp _ _).symm.trans <| (Indexing.splitDiagram_eq P (m.over f x)).trans (P.map_comp _ _)

def algebras (A : SplitDiagram J DGCat) : (s.algebras A).Hom (t.algebras A) where
  app i := (m.atRow i).realize A
  natural e := .of_eq (AlgebraDiagram.Map.ext (funext fun x => m.naturality_on_edges A e x))

def representation (P : RepLift.SplitLift A) :
    AlgebraRepFamily.Map (m.algebras A) (s.representation P) (t.representation P) where
  app i := ((m.atRow i).realize P.total).algebraRep
  natural e := AlgebraRep.Map.Agree.same (fun x => m.naturality_on_edges P.total e x)

end Move
end DiagramFamily
end

open OAI.CategoryTheory.DG.PathColor hiding Diagram

abbrev positiveFamily (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    DiagramFamily (labelQuiver h Y) (UnspacedBoundaries h Y) where
  familyDiagram := positiveDiagram h Y
  link f := {
    app := positiveTransport f
    active := positiveTransport_active f
    nat i := pathTransport_natural f _ (OAI.CategoryTheory.DG.PathColor.change_edgeContext _ i.hom)
    fst p := (pathTransport_natural f _ (OAI.CategoryTheory.DG.PathColor.change_edgeContext _ p.fst)).symm
    snd p := (pathTransport_natural f _ (OAI.CategoryTheory.DG.PathColor.change_edgeContext _ p.snd)).symm
  }

abbrev fixedFamily (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    DiagramFamily (labelQuiver h Y) (FixedDiagrams h Y) where
  familyDiagram i := (CupTransport.fixedDiagram h Y i).algebraDiagram
  link f := {
    app x := fixedTransport f (CenteredString.plain false x)
    active x := fixedTransport_active f (CenteredString.plain false x)
    nat i := fixedTransport_natural f (CenteredString.Path.plainHom i)
    fst p := (fixedTransport_fst f (.of_vertexString _ _ p)).symm
    snd p := (fixedTransport_snd f (.of_vertexString _ _ p)).symm
  }

abbrev comparison (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :
    DiagramFamily.Move (fixedFamily h Y) ((positiveFamily h Y).into (doubleToFixedS h Y)) where
  atRow _ := {
    app := doubleComparison
    active := doubleComparison_active
    nat := doubleComparison_map
    fst p := (doubleComparison_fst p).symm
    snd p := (doubleComparison_snd p).symm
  }
  «over» f x := doubleComparison_fixedTransport x f

abbrev positiveAlgebra (E : UnframedDiagram h Y) := (positiveFamily h Y).algebras E

abbrev envelopingAlgebra (E : UnframedDiagram h Y) := (pairingDiagram E).envelopingAlgebra

def mapAlgebras (E : UnframedDiagram h Y) :
    (envelopingAlgebra E).Hom (positiveAlgebra (MirrorComparison.paired E)) :=
  (comparison h Y).algebras (ReflectedComposition.fixedDiagram E)

variable {E : UnframedDiagram h Y}

abbrev solutionFamily (E : UnframedDiagram h Y) : AlgebraRepFamily (envelopingAlgebra E) where
  obj i := DoubledAlgebra.algebraRep ((pairingDiagram E).obj i)
  map f := DoubledAlgebra.map ((pairingDiagram E).map f)

abbrev fixedRepresentation (P : RepLift.SplitLift (ReflectedComposition.fixedDiagram E)) :
    AlgebraRepFamily (envelopingAlgebra E) :=
  (fixedFamily h Y).representation P

def mapRepresentation (P : RepLift.SplitLift (ReflectedComposition.fixedDiagram E)) :
    AlgebraRepFamily.Map (mapAlgebras E) (fixedRepresentation P)
      ((positiveFamily h Y).representation (P.reindex (doubleToFixedS h Y))) :=
  (comparison h Y).representation P

open OAI.CategoryTheory.DG.TotalRepOver

private lemma quasi_eq {J : Type} [SmallCategory J] [HasProjections J]
    (X : SplitDiagram J TotalRep) {x y : J} {e : x = y}
    (a : Active (eqToHom e)) :
    FiberQuasi (X.map a) := by
  subst e
  rw [X.map_id]
  exact FiberQuasi.ofIso _

lemma mapRepresentation_quasi (P : RepLift.SplitLift (ReflectedComposition.fixedDiagram E)) :
    (mapRepresentation P).Quasi :=
  fun _ x => quasi_eq P.total (doubleComparison_active x)

private lemma square {V W : Type} {j : V → W}
    {A B : AlgebraDiagram V DGCat} {A' B' : AlgebraDiagram W DGCat}
    {m : AlgebraDiagram.Map j A A'} {n : AlgebraDiagram.Map j B B'}
    {s : AlgebraDiagram.Map id A B} {t : AlgebraDiagram.Map id A' B'}
    {U : AlgebraRep A} {U' : AlgebraRep A'} {T : AlgebraRep B} {T' : AlgebraRep B'}
    {a : AlgebraRep.Map m U U'} {b : AlgebraRep.Map n T T'}
    {c : AlgebraRep.Map s U T} {d : AlgebraRep.Map t U' T'}
    (h : ∀ x, a.total.app x ≫ d.total.app (x.relabel j) =
      c.total.app x ≫ b.total.app x) :
    (a.comp d).Same (c.comp b) :=
  AlgebraRep.Map.Agree.same h

private lemma realization_recursive {J : Type} [SmallCategory J] [HasProjections J]
    {R : Recursion (ActiveCat J)}
    {V' : Type} (s : Indexing V' J) (X : SplitDiagram J TotalRep) (t : R.IsBicartesian X.activeCat)
    (c : ∀ {x} (h : CenteredString.CanPull x), R.PullClosure
        (arrow (s.active (CenteredString.pullStep h))))
    (e : ∀ {x} (h : CenteredString.CanPush x), R.PushClosure
        (arrow (s.active (CenteredString.pushStep h)))) :
    (CenteredString.recursion false V').IsBicartesian (s.act X) where
  pullCartesian := fun {_} h => Recursion.PullCartesian.of_pullClosure t.pullCartesian (c h)
  pushCocartesian := fun {_} h => Recursion.PushCocartesian.of_pushClosure t.pushCocartesian (e h)

section
variable {P : RepLift.SplitLift (ReflectedComposition.fixedDiagram E)}

def RecursiveSolution (P : RepLift.SplitLift (ReflectedComposition.fixedDiagram E)) : Prop :=
  ∃ s : ArityRecursion h Y, s.recursion.IsBicartesian P.total.activeCat

namespace RecursiveSolution
variable (t : RecursiveSolution P) {i j : I}
include t

lemma support (i : I) :
    (CenteredString.recursion false (Labels h Y i)).IsBicartesian
      ((CupTransport.fixedDiagram h Y i).act P.total) := by
  obtain ⟨s, u⟩ := t
  exact realization_recursive (CupTransport.fixedDiagram h Y i) P.total u (fixedDiagram_contract s)
    (fixedDiagram_expand s)

abbrev solution (i : I) : DoubledAlgebra.AlgebraLift ((pairingDiagram E).obj i) :=
  ((CupTransport.fixedDiagram h Y i).algebraData P.total).algebraLift (t.support i).pullCartesian
    (t.support i).pushCocartesian

omit t

def mapAlongEdge (P : RepLift.SplitLift (ReflectedComposition.fixedDiagram E))
    (f : (labelQuiver h Y).Edge i j) :
    (CupTransport.fixedDiagram h Y i).act P.total ⟶ relabel f ⋙
      (CupTransport.fixedDiagram h Y j).act P.total where
  app x := P.total.map (fixedTransport_active f x)
  naturality _ _ g :=
    (P.total.map_comp _ _).symm.trans ((Indexing.splitDiagram_eq P.total (fixedTransport_natural f g)).trans
      (P.total.map_comp _ _))

lemma keeps (P : RepLift.SplitLift (ReflectedComposition.fixedDiagram E))
    (f : (labelQuiver h Y).Edge i j) :
    ((CupTransport.fixedDiagram h Y i).algebraData P.total).Preserves
      ((CupTransport.fixedDiagram h Y j).algebraData P.total)
      (mapAlongEdge P f) (j := mapLabels f) where
  unit v := P.total.unit_natural (fixedTransport_active f (CenteredString.start v)) _ _
  split := fun {_ _ _} p => P.total.natural _ _ _ _ _
    (fixedTransport_fst f p).symm (fixedTransport_snd f p).symm

private lemma bridge
    {R S : Type} {j : R → S} {X : PathColor.Diagram R} {Y' : PathColor.Diagram S}
    (d : PathColor.DiagramMap j X Y')
    (H : DoubledAlgebra.AlgebraLift X) (H' : DoubledAlgebra.AlgebraLift Y')
    (g : H.Change H' (DoubledAlgebra.move d))
    (u : H.total.unitData.Preserves H'.total.unitData g.total)
    (x) :
    (DoubledAlgebra.map d).total.app x ≫ ((DoubledAlgebra.algebraLift Y').bridge H').total.app
      (x.relabel j) =
      ((DoubledAlgebra.algebraLift X).bridge H).total.app x ≫ g.total.app
        (CenteredString.plain false x) := by
  rw [← H.send_unique H' (DoubledAlgebra.preserves d) g u]
  exact congrArg (fun a => a.total.app x)
    ((DoubledAlgebra.algebraLift X).bridge_natural (DoubledAlgebra.algebraLift Y') H H' (DoubledAlgebra.preserves d))

include t

private def changeOf (f : (labelQuiver h Y).Edge i j) :
    (t.solution i).Change (t.solution j) (DoubledAlgebra.move ((pairingDiagram E).map f)) where
  repr x := ((mapAlongEdge P f).app x).hom
  repr_natural x := (mapAlongEdge P f).naturality x

private def resolutionMap (i : I) : (solutionFamily E).obj i ⟶ (fixedRepresentation P).obj i :=
  (DoubledAlgebra.algebraLift _).bridge (t.solution i)

private lemma resolutionMap_eq (i : I) (x) :
    (t.resolutionMap i).total.app x =
      ((DoubledAlgebra.algebraLift _).bridge (t.solution i)).total.app x := rfl

private lemma mapAlongEdge_eq (f : (labelQuiver h Y).Edge i j) (x) :
    ((fixedRepresentation P).map f).total.app x =
      (t.changeOf f).total.app (CenteredString.plain false x) := rfl

private lemma preservesUnit (f : (labelQuiver h Y).Edge i j) :
    (t.solution i).total.unitData.Preserves (t.solution j).total.unitData (t.changeOf f).total :=
  (RecursiveSolution.keeps P f).unit

private lemma resolutionMap_natural (f : (labelQuiver h Y).Edge i j) (x) :
    ((solutionFamily E).map f).total.app x ≫ (t.resolutionMap j).total.app
      (x.relabel (mapLabels f)) =
      (t.resolutionMap i).total.app x ≫ ((fixedRepresentation P).map f).total.app x := by
  rw [t.resolutionMap_eq j _, t.resolutionMap_eq i _, t.mapAlongEdge_eq f _]
  exact bridge ((pairingDiagram E).map f) _ _ _ (t.preservesUnit f) x

def solutionComparison : AlgebraRepFamily.Hom (solutionFamily E) (fixedRepresentation P) where
  app := t.resolutionMap
  natural f := CupTransport.square (t.resolutionMap_natural f)

lemma solutionComparison_quasi : t.solutionComparison.Quasi := fun i =>
  WeakEq.iso ((DoubledAlgebra.algebraLift _).bridge (t.solution i))

end RecursiveSolution
end

section

variable {D : ColorQuiver} (c : DegreeFunction D)
  {U : AlgebraFamily D} {K : AlgebraRepFamily U}
  {J : Type} [SmallCategory J] [HasProjections J]
  (w : AdditiveWeight J) (s : DiagramFamily D J) {A : SplitDiagram J DGCat}
  {P : RepLift.SplitLift A}
  {a : U.Hom (s.algebras A)}
  (f : AlgebraRepFamily.Map a K (s.representation P))

abbrev shiftFamily (K : AlgebraRepFamily U) : AlgebraRepFamily U where
  obj i := (K.obj i).twist (c.fn i)
  map e := (K.map e).twist (c.eq e)

def CompatibleDegrees :=
  ∀ i (x : VertexString (D.Colors i)),
    x.endpointShift (c.fn i) = w.val ((s.familyDiagram i).obj x)

variable (h : CompatibleDegrees c w s)

def CompatibleDegrees.degreeMap (h : CompatibleDegrees c w s) (i) :
    (QDegree.endpointShift (c.fn i)).Hom ((s.familyDiagram i).realize w.diagram) where
  app x := QDegree.hom (h i x)
  maps := by constructor <;> intros <;> apply Subsingleton.elim

private lemma postcompose_algebraMap {C : Type*} [Category* C] [MonoidalCategory C]
    {D' : Type*} [Category* D'] [MonoidalCategory D']
    {F : C ⥤ D'} [F.OplaxMonoidal] [IsIso (Functor.OplaxMonoidal.η F)]
    {V' : Type} {A' B' : AlgebraDiagram V' C}
    (H : OplaxStructureMaps F) (a : AlgebraDiagram.Map id A' B') :
    AlgebraDiagram.Maps id (H.algebraDiagram A') (B'.post F)
      (fun x => F.map (a.app x)) := by
  rw [H.eq_standard]
  exact (a.post F).maps

private lemma repComparison_square {V W : Type} {j : V → W}
    {A B : AlgebraDiagram V DGCat} {A' B' : AlgebraDiagram W DGCat}
    {m : AlgebraDiagram.Map j A A'} {n : AlgebraDiagram.Map j B B'}
    {s : AlgebraDiagram.Map id A B} {t : AlgebraDiagram.Map id A' B'}
    {U : AlgebraRep A} {U' : AlgebraRep A'} {T : AlgebraRep B} {T' : AlgebraRep B'}
    {a : AlgebraRep.Map m U U'} {b : AlgebraRep.Map n T T'}
    {c : AlgebraRep.Map s U T} {d : AlgebraRep.Map t U' T'}
    (h : (a.comp d).Same (c.comp b))
    (x) {i j' k l : ℤ} (ij : i = j') (ik : i = k) (jl : j' = l) (kl : k = l) :
    TotalRep.shiftQMap ij (a.total.app x) ≫ TotalRep.shiftQMap jl (d.total.app (x.relabel j)) =
      TotalRep.shiftQMap ik (c.total.app x) ≫ TotalRep.shiftQMap kl (b.total.app x) :=
  congrArg (TotalRep.shiftQMap (ij.trans jl)) (h.agree x)

def shiftedMap (h : CompatibleDegrees c w s) (f : AlgebraRepFamily.Map a K (s.representation P)) :
    AlgebraRepFamily.Map a (shiftFamily c K) (s.representation (P.shift w)) where
  app i := {
    app x := DGModule.shiftQOver (h i x) ((f.app i).app x)
    maps := postcompose_algebraMap TotalRep.shiftQFormula
      ((CompatibleDegrees.degreeMap c w s h i).pair (f.app i).total)
  }
  natural {i j} e := CupTransport.square (fun x =>
    repComparison_square (f.natural e) x (VertexString.endpointShift_relabel (c.eq e) x) (h i x)
      (h j (x.relabel (D.mapColors e))) (w.active ((s.link e).active x)))

lemma shiftedMap_quasi (h : CompatibleDegrees c w s) (f : AlgebraRepFamily.Map a K
      (s.representation P))
    (q : f.Quasi) : (shiftedMap c w s h f).Quasi :=
  fun i x => (DGModule.weakEq_shiftQOver (h i x) _).mpr (q i x)

end

lemma agreement (d : QuantumGrading h Y) :
    CompatibleDegrees (boundaryDegree h Y) d.grading (positiveFamily h Y) :=
  fun i x => (d.includeSingleton_val i x).symm

abbrev shiftedSolution (E : UnframedDiagram h Y) :=
  shiftFamily (boundaryDegree h Y) (solutionFamily E)

section
variable {D : ColorQuiver} {U V : AlgebraFamily D} {a : U.Hom V}
  {K L : AlgebraRepFamily U} {M : AlgebraRepFamily V}

def precompose (f : K.Hom L) (g : AlgebraRepFamily.Map a L M) :
    AlgebraRepFamily.Map a K M :=
  f.comp g

lemma precompose_quasi {f : K.Hom L} {g : AlgebraRepFamily.Map a L M}
    (p : f.Quasi) (q : g.Quasi) : (precompose f g).Quasi :=
  p.comp q

end

def RecursiveSolution.shiftedComparison {P : RepLift.SplitLift
      (ReflectedComposition.fixedDiagram E)} (t : RecursiveSolution P) (d : QuantumGrading h Y) :
    AlgebraRepFamily.Map (mapAlgebras E) (shiftedSolution E)
      ((positiveFamily h Y).representation ((P.reindex (doubleToFixedS h Y)).shift d.grading)) :=
  shiftedMap _ _ _ (agreement d) (precompose t.solutionComparison (mapRepresentation P))

lemma RecursiveSolution.shiftedComparison_quasi {P : RepLift.SplitLift
      (ReflectedComposition.fixedDiagram E)} (t : RecursiveSolution P) (d : QuantumGrading h Y) :
    (t.shiftedComparison d).Quasi :=
  shiftedMap_quasi _ _ _ (agreement d) _ (precompose_quasi t.solutionComparison_quasi
      (mapRepresentation_quasi P))

end

end OAI.Geometry.Skein.CupTransport
