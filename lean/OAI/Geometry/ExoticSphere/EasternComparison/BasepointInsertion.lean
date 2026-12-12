import OAI.CategoryTheory.DG.ConstantInsertion
import OAI.Geometry.ExoticSphere.EasternComparison.MatchedDiagrams
import OAI.Geometry.Skein.Collar.GuidedPaths
import OAI.Geometry.Skein.CutFamilies
import OAI.Geometry.Skein.SeamGrammar.Stacking

/-!
Insertion of a pair of marked basepoints is compatible with relabelling and generation of the
diagram.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace EasternComparison

open OAI.CategoryTheory.DG Excision.ChamberSquare _root_.CategoryTheory
open Category OAI.CategoryTheory.DG.SplitSeam
open Skein.SeamAction Skein.Collar Skein.EnhancedSewing
open Skein.SeamGrammar

namespace BasepointKeys

variable {d : SplitSeam.{0}}

abbrev baseTerm (k : d.Key) : SubstitutionSystem.Term ctx⟦⟧ k.slot :=
  d.keyColors.key k _

theorem term_baseTerm (k : d.Key) :
    (SplitSeam.insertKey k).underlying = termArrow (baseTerm k) :=
  ((termArrow_eq ..).mpr rfl).symm

section
variable {i : d.West} {j : d.East} {p : d.Node}

def insertPair (x : d.WestMark i p) (y : d.EastMark j p) :=
  SplitSeam.insertKey (.east y) ≫ SplitSeam.westHere x j

theorem insertPair_un (x : d.WestMark i p) (y : d.EastMark j p) :
    (insertPair x y).underlying = constantPair (baseTerm (.west x)) (baseTerm (.east y)) :=
  by
    apply SplitSeam.ext_arrow
    exact Fin.cases (by rfl) (Fin.cases (by rfl) (fun i => Fin.elim0 i))

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (R : CutAction h Y d)

lemma interpret_baseTerm (k : d.Key) :
    R.rename.normalizedTerm (baseTerm k) = R.values k :=
  (R.placementSystem.interpret_key R.values k ctx⟦⟧).trans
    (Inset.weakenClosed_nil _)

lemma insert_term (k : d.Key) :
    R.rename.functor.map (SplitSeam.insertKey k).underlying =
      termArrow (R.values k) := by
  rw [term_baseTerm, SubstitutionMap.map_termArrow, interpret_baseTerm]

lemma insertPair_rename (x : d.WestMark i p) (y : d.EastMark j p) :
    R.rename.functor.map (insertPair x y).underlying =
      constantPair (R.values (.west x)) (R.values (.east y)) := by
  rw [insertPair_un, SubstitutionMap.map_pair, interpret_baseTerm, interpret_baseTerm]

end

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (T : CutFamily Y)
  (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

abbrev cutPairingDiagram := (T.cutAction h).rename.preservesSlots.pullObj E

lemma evaluate (k : (T.splitDiagram h).Key) :
    (cutPairingDiagram T E).nullaryValue (SplitSeam.insertKey k) =
      E.closedTermValue (T.slotLabel k).erase :=
  congrArg (E.nullaryObject _) (insert_term (T.cutAction h) k)

variable {E}

lemma generation {F : Skein.SpatialAlgebra.GlobalDiagram h} (S : ComparisonSpan F E)
    (p : (T.splitDiagram h).Node) : Generation (cutPairingDiagram T E) p where
  west i M hm := by
    refine (S.dk_toClasses ((T.west i).west p)).morita.2 M (fun x => ?_)
    have h := hm x
    dsimp only at h
    rw [evaluate] at h
    exact h
  east j M hm := by
    refine (S.dk_toClasses ((T.east j).east p)).morita.2 M (fun x => ?_)
    have h := hm x
    dsimp only at h
    rw [evaluate] at h
    exact h

variable {i : (T.splitDiagram h).West} {j : (T.splitDiagram h).East} (p : (T.splitDiagram h).Node)
  (x : MarkedObject E ((T.west i).west p)) (y : MarkedObject E ((T.east j).east p))

lemma eval_insertPair :
    (cutPairingDiagram T E).nullaryValue
      (insertPair (d := T.splitDiagram h) (i := i) (j := j) (p := p) x.closedExpression
          y.closedExpression) =
      x.both y :=
  (congrArg (E.nullaryObject _)
    (insertPair_rename (d := T.splitDiagram h) (T.cutAction h) (p := p) (i := i) (j := j) x.closedExpression y.closedExpression)).trans
      (x.both_stereo y).symm

lemma evalInsertPair_eq (k : (T.splitDiagram h).WestMark i p)
    (l : (T.splitDiagram h).EastMark j p)
    (hx : x.closedExpression = k) (hy : y.closedExpression = l) :
    (cutPairingDiagram T E).nullaryValue (insertPair k l) = x.both y :=
  hx ▸ hy ▸ eval_insertPair T p x y

end BasepointKeys
end EasternComparison

end

end OAI.Geometry.ExoticSphere
