import OAI.Geometry.Skein.PerfectActionComparison
import OAI.Geometry.Skein.SpatialAlgebra.Hulls
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
The hulls of reflected chamber fibers carry a cylinder algebra compatible with phase forgetting.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

/-! ## `TangleOperad` on a `PhasePair` reflection -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.Bimodule.comp
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp)

namespace CategoryTheory.BigradedDG.Morita.PerfectHulls

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

lemma morita (H : PerfectHulls) (A : IndexedCategory I) :
    MarkedDG.Morita (H.hull A).inclusion.markedMap :=
  ⟨(H.hull A).fullyFaithful, (H.hull A).generates⟩

lemma equivalent_extendMap (H : PerfectHulls) {f : I → J} (F : QuasiFunctor A B f) :
    MarkedDG.EquivalentArrows ((H.hull A).inclusion.markedMap ≫ (H.extendMap F).lift.marked)
      (F.markedMap ≫ (H.hull B).inclusion.markedMap) :=
  (MarkedDG.equivalentArrows_marked (F := (H.hull A).inclusion.compose
        (H.extendMap F).lift.underlying)
    (G := F.compose (H.hull B).inclusion)).mpr ⟨(H.extendMap F).comparison.symm⟩

end CategoryTheory.BigradedDG.Morita.PerfectHulls

namespace Geometry.Skein.SpatialAlgebra.PhasePair.Reflection

private lemma clip {X Y X' Y' U V : MarkedDG}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} {p : X ⟶ X'} {q : Y ⟶ Y'}
    {b : U ⟶ V} {f : X ⟶ U} {g : Y ⟶ V} {f' : X' ⟶ U} {g' : Y' ⟶ V}
    (e : a ≫ q = p ≫ a')
    (r : p ≫ f' = f) (s : q ≫ g' = g) (m : MarkedDG.Morita p) :
    MarkedDG.EquivalentArrows (f ≫ b) (a ≫ g) ↔ MarkedDG.EquivalentArrows (f' ≫ b) (a' ≫ g') := by
  rw [← r, ← s, ← assoc a, e, assoc, assoc]
  exact ⟨m.cancel, fun t => t.pre p⟩

variable {S : PhasePair} (R : S.Reflection) (H : CategoryTheory.BigradedDG.Morita.PerfectHulls)
variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}

open TangleOperad (assignment)

def hullFamily : TangleOperad.Assignments :=
  fun c => ⟨_, (H.hull (S.on c)).perfect, (H.hull (S.on c)).includeObj⟩

abbrev hullAt (i : TangleOperad.Color h M) : TangleOperad.TangleAssignment i.background :=
  assignment H R.diskAction (hullFamily (S := S) H) i

abbrev includeLabels (s : PhasedSite h) : (R.diskAction.C s).indexed ⟶ (S.on (site s)).indexed :=
  strict (enterPhasedFiber (S.globalDiagram h) s)

local instance ladder_isIso (s : PhasedSite h) : IsIso (R.includeLabels s) :=
  inferInstanceAs (IsIso (MarkedDG.Q.map (enterPhasedFiber (S.globalDiagram h) s)))

def cylinderAlgebra (i : TangleOperad.Color h M) :
    (S.on i.background).indexed ⟶ (R.hullAt H i).category.marked := by
  induction i using TangleOperad.Color.cases with
  | twisted b => exact (H.hull (S.on b)).inclusion.markedMap
  | legacy b =>
    exact inv (R.includeLabels ⟨M, b⟩) ≫ (H.hull (R.diskAction.C ⟨M, b⟩)).inclusion.markedMap

lemma ladder_cylinderAlgebra (s : PhasedSite h) :
    R.includeLabels s ≫ R.cylinderAlgebra H (TangleOperad.Color.ofBoundary s) =
      (H.hull (R.diskAction.C s)).inclusion.markedMap :=
  IsIso.hom_inv_id_assoc (R.includeLabels s) (H.hull (R.diskAction.C s)).inclusion.markedMap

lemma cylinderAlgebra_obj (i : TangleOperad.Color h M) :
    (R.cylinderAlgebra H i).obj = (R.hullAt H i).objectOfTangle := by
  induction i using TangleOperad.Color.cases with
  | twisted => rfl
  | legacy b =>
    let s : PhasedSite h := ⟨M, b⟩
    funext a
    exact congrArg (fun f => MarkedDG.Hom.obj f (basedTangle s a)) (R.ladder_cylinderAlgebra H s)

lemma cylinderAlgebra_morita (i : TangleOperad.Color h M) :
    MarkedDG.Morita (R.cylinderAlgebra H i) := by
  induction i using TangleOperad.Color.cases with
  | twisted b => exact H.morita (S.on b)
  | legacy b =>
    let s : PhasedSite h := ⟨M, b⟩
    exact (MarkedDG.morita_of_iso (inv (R.includeLabels s))).comp (H.morita (R.diskAction.C s))

def forgetOnHull (i : TangleOperad.Color .lifted M) :
    (R.hullAt H i).category ⥤ₕ (R.hullAt H i.forgetPhase).category := by
  induction i using TangleOperad.Color.cases with
  | twisted b => exact (H.extendMap (fieldGraph (S.forgetPhaseBackground b))).lift
  | legacy b => exact (H.extendMap (R.forgetfulTransport.forgetPhase ⟨M,b⟩)).lift

lemma ladder_forgetfulTransport (s : PhasedSite .lifted) :
    (R.forgetfulTransport.forgetPhase s).markedMap ≫ R.includeLabels s.forget =
      R.includeLabels s ≫ strict (S.forgetPhaseBackground (site s)) :=
  (strict_comp (S.down s) (enterPhasedFiber _ s.forget)).symm.trans
    (strict_comp (enterPhasedFiber _ s) (S.forgetPhaseBackground (site s)))

lemma forgetOnHull_cylinderAlgebra (i : TangleOperad.Color .lifted M) :
    MarkedDG.EquivalentArrows (R.cylinderAlgebra H i ≫ (R.forgetOnHull H i).marked)
      (strict (S.forgetPhaseBackground i.background) ≫ R.cylinderAlgebra H i.forgetPhase) := by
  induction i using TangleOperad.Color.cases with
  | twisted b => exact H.equivalent_extendMap (fieldGraph (S.forgetPhaseBackground b))
  | legacy b =>
    let s : PhasedSite .lifted := ⟨M, b⟩
    exact (clip (R.ladder_forgetfulTransport s) (R.ladder_cylinderAlgebra H s)
      (R.ladder_cylinderAlgebra H s.forget) (MarkedDG.morita_of_iso _)).mp (H.equivalent_extendMap (R.forgetfulTransport.forgetPhase s))

def hulls : Hulls S where
  hullCategory i := (R.hullAt H i).category
  complete i := (R.hullAt H i).closedUnderConesAndRetracts
  obj i := (R.hullAt H i).objectOfTangle
  includeInHull := R.cylinderAlgebra H
  includeInHull_obj := R.cylinderAlgebra_obj H
  morita := R.cylinderAlgebra_morita H
  forgetPhase := R.forgetOnHull H
  forgetPhase_includeInHull := R.forgetOnHull_cylinderAlgebra H

def hullComparison : TangleOperad.PerfectAction H R.diskAction where
  assignments := hullFamily (S := S) H
  operation i k p := ((R.hulls H).action i k p).obj
  forgetPhase := R.forgetOnHull H

def hullData : (R.hullComparison H).action.OperadLaws := (R.hulls H).pack

lemma tangleOperadFull (g : S.Covered) : (R.hullData H).Full :=
  (R.hulls H).full g

lemma tangleOperadClear :
    (R.hullComparison H).ExtendsPhaseErasure R.forgetfulTransport := fun _ => rfl

lemma hullComparison_forgetFullyFaithful
    (e : ∀ {M : Manifold.Collars.CollaredPiece 2} (b : Background .lifted M),
      Subsingleton (Topology.HermitianLine.Hc M.inside.X 0) → Subsingleton
        (Topology.HermitianLine.Hc M.inside.X 1) →
        DGCat.QuasiFullyFaithful (S.forgetPhaseBackground b)) :
    (R.hullComparison H).action.ForgetFullyFaithful :=
  fun i h k => (R.hulls H).ff_forgetPhase i (e i.background h k)

section Legacy

variable {s t u : PhasedSite h}

lemma ladder_one (p : UnaryOp s t) :
    (R.diskAction.one p).markedMap ≫ R.includeLabels t =
      R.includeLabels s ≫ strict (push (S.globalDiagram _) (PhasedTangle.phasedUnary p)) :=
  (strict_comp (SpatialAlgebra.phasedUnary (S.globalDiagram h) p) (enterPhasedFiber _ t)).symm.trans
    (strict_comp (enterPhasedFiber _ s) (push (S.globalDiagram _) (PhasedTangle.phasedUnary p)))

lemma ladder_two (p : BinaryOp s t u) :
    (R.diskAction.binaryOp p).markedMap ≫ R.includeLabels u =
      (R.includeLabels s ⊗ₘ R.includeLabels t) ≫ (S.isLocal _).pair (phasedBinary p) := by
  rw [R.diskAction_binary_markedMap]
  exact (S.isLocal _).phasedBinary_enter p

lemma arrowEquivalence_chamberOne (p : UnaryOp s t) :
    MarkedDG.EquivalentArrows
      ((H.hull (R.diskAction.C s)).inclusion.markedMap ≫
          ((R.hullData H).inducedFunctorOne p).marked)
      ((R.diskAction.one p).markedMap ≫ (H.hull (R.diskAction.C t)).inclusion.markedMap) :=
  (clip (R.ladder_one p) (R.ladder_cylinderAlgebra H s) (R.ladder_cylinderAlgebra H t)
    (MarkedDG.morita_of_iso _)).mpr
    ((R.hulls H).extend_one (TangleOperad.Color.ofBoundary s) (TangleOperad.Color.ofBoundary t) (PhasedTangle.phasedUnary p))

lemma arrowEquivalence_chamberTwo (p : BinaryOp s t u) :
    MarkedDG.EquivalentArrows
      (((H.hull (R.diskAction.C s)).inclusion.tensor
            (H.hull (R.diskAction.C t)).inclusion).markedMap ≫
        ((R.hullData H).inducedFunctorTwo p).underlying.markedMap)
      ((R.diskAction.binaryOp p).markedMap ≫ (H.hull (R.diskAction.C u)).inclusion.markedMap) := by
  have r : (R.includeLabels s ⊗ₘ R.includeLabels t) ≫
        (R.cylinderAlgebra H (TangleOperad.Color.ofBoundary s) ⊗ₘ R.cylinderAlgebra H (TangleOperad.Color.ofBoundary t)) =
      ((H.hull (R.diskAction.C s)).inclusion.tensor (H.hull (R.diskAction.C t)).inclusion).markedMap := by
    rw [tensorHom_comp_tensorHom, ladder_cylinderAlgebra, ladder_cylinderAlgebra,
        MarkedDG.marked_box]
  exact (clip (R.ladder_two p) r (R.ladder_cylinderAlgebra H u) (MarkedDG.morita_of_iso _)).mpr
    ((R.hulls H).extend_two (fun j => TangleOperad.Color.ofBoundary (pairAt s t j))
      (TangleOperad.Color.ofBoundary u) (phasedBinary p))

lemma arrowEquivalence_chamberMap (p : UnaryOp s t) :
    MarkedDG.EquivalentArrows ((R.hullData H).inducedFunctorOne p).marked
      (H.extendMap (R.diskAction.one p)).lift.marked :=
  (H.morita (R.diskAction.C s)).cancel
    ((R.arrowEquivalence_chamberOne H p).trans (H.equivalent_extendMap _).symm)

end Legacy

def hullCompatible : (R.hullComparison H).Comparison (R.hullData H) where
  unaryEquiv p := ((MarkedDG.equivalentArrows_op ..).mp (R.arrowEquivalence_chamberMap H p)).some
  unaryAlongHull p := Classical.choice (MarkedDG.equivalentArrows_marked.mp (R.arrowEquivalence_chamberOne H p))
  binaryAlongHull p := Classical.choice (MarkedDG.equivalentArrows_marked.mp (R.arrowEquivalence_chamberTwo H p))

end Geometry.Skein.SpatialAlgebra.PhasePair.Reflection

end

end OAI
