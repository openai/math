import OAI.CategoryTheory.DG.SeamRigidity
import OAI.Geometry.Skein.CutFamilies

/-!
Segal, rigidity and base-change conditions for a system of seam actions.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Collar

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

namespace CutFamily

variable (R : CutFamily Y)

abbrev test :=
  (R.cutAction h).rename.preservesSlots.pullObj E

/-- Pair pullback. -/
abbrev testPair (k : (R.splitDiagram h).Pair) :=
  k.preservesCuts.pullObj (R.test E)

end CutFamily

structure ExcisionLaws : Prop where
  segal : E.Segal
  rigid {Y : Manifold.Collars.OrientedManifold 2} (R : CutFamily Y) (k : (R.splitDiagram h).Pair) : (R.testPair E k).Rigid
  excises {Y : Manifold.Collars.OrientedManifold 2} (R : CutFamily Y) (k : (R.splitDiagram h).Pair) :
    IsHocolim (ho ((R.testPair E k).joinCone trivial))

namespace ExcisionLaws
variable {E}

lemma segal_test (H : ExcisionLaws E) (R : CutFamily Y) : (R.test E).Segal :=
  H.segal.pull _

lemma segal_testPair (H : ExcisionLaws E) (R : CutFamily Y) (k : (R.splitDiagram h).Pair) :
    (R.testPair E k).Segal :=
  (H.segal_test R).pull _

lemma bc [BarGluing.HasBarGluing] (H : ExcisionLaws E)
    (R : CutFamily Y) (k : (R.splitDiagram h).Pair)
    {p q : (R.splitDiagram h).Node} (x : (R.splitDiagram h).WestMark k.west p)
    (y : (R.splitDiagram h).EastMark k.east q) :
    TwoSidedBeckChevalley ((R.test E).act (SplitSeam.eastAct p y))
      ((R.test E).act (SplitSeam.westAct x q))
      ((R.test E).act (SplitSeam.westJoin x (k.opens trivial)))
      ((R.test E).act (SplitSeam.eastJoin y (k.opens trivial))) :=
  BarGluing.HasBarGluing.join_splitSeam k trivial (H.segal_test R) (H.rigid R k) (H.excises R k) x y

end ExcisionLaws

end

end OAI.Geometry.Skein.SeamAction
