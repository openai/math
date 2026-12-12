import OAI.Geometry.ExoticSphere.Disk.DiskComparison
import OAI.Geometry.Skein.DiskEnhancement.OrderedBoundaries
import OAI.Geometry.Skein.SpatialAlgebra.CalibratedEvaluation
import OAI.Geometry.Skein.SpatialAlgebra.Envelope

/-!
A calibrated spatial model identifies the actions on cohomology and preserves paths and reflection.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie TangleCategory Skein
  SpatialAlgebra

open DiskEnhancement ExoticSphere.Disk.Matching SignedDisk

variable [HasMovieOperations] [IntervalOperations]
variable {K : BallOperations} {films : FilmComposition K} {P : Placements K} {k : CylinderModels K}
  {c : BareComparison k films P}
variable {D : Sector} {V : TangleAction K P.toTangleOperations D} {M : TangleComparison films P V}

variable {S : PhasePair} {R : S.Reflection}

def Calibration.diskHistory (n : Calibration k R) :
    DiskCohomologyMap (k.obj .bare) (S.globalDiagram .bare) :=
  fun x y => inv (n.map (boundaryPair x y).signature)

omit [HasMovieOperations] in

def PreservesPaths (T : TangleOperations) : Prop :=
  ∀ {F : GlobalDiagram .bare} (s : IsLocal F) (x y z : FrameRow),
    s.pair (ordinaryBinary (T.stack x y z)) = geometricStack s x y z

variable {o : PrismExtension (k.obj .bare)} {atom : CouponArray.Atom} {v : CouponArray.ArrayAction}

structure CalibratedModel (a : RigidEnhancement c M) (m : Model v o a.lift atom) where
  phasePair : PhasePair
  reflectionData : phasePair.Reflection
  calibration : Calibration k reflectionData
  diskHistory : StackComparison a.lift (phasePair.isLocal .bare) calibration.diskHistory
  diskComparison : FamilyComparison (phasePair.isLocal .bare) m.chart.image
  diskGenerated : phasePair.DiskGenerated
  covered : phasePair.Covered
  preservesPaths : PreservesPaths P.toTangleOperations

namespace CalibratedModel

variable {a : RigidEnhancement c M} {m : Model v o a.lift atom}
variable (s : CalibratedModel a m)

open OAI.CategoryTheory.DG.MarkedDG (strict)
open Calibration

abbrev compare (x y : FrameRow) :
    (s.phasePair.places.C (diskSite x y)).indexed ⟶ a.lift.cat x y :=
  strict (enterBareFiber _ _) ≫ s.diskHistory.step x y

lemma compare_obj (x y : FrameRow) :
    (s.compare x y).obj = castAct := by
  rw [compare, MarkedDG.comp_obj, s.diskHistory.obj]; rfl

abbrev modelOnHomology (x y : FrameRow) :
    (s.phasePair.places.C (diskSite x y)).asBimoduleObject ⟶ DiskEnhancement.fiber
      (k.obj .bare) x y :=
  (s.compare x y).cohomology ≫ (a.lift.cell x y).link.hom

lemma modelOnHomology_comp (x y : FrameRow) :
    s.modelOnHomology x y ≫ s.calibration.map (boundaryPair x y).signature =
      includeHomology s.phasePair (diskSite x y) := by
  have h : s.calibration.diskHistory x y ≫ s.calibration.map (boundaryPair x y).signature = 𝟙 _ :=
    IsIso.inv_hom_id _
  erw [modelOnHomology, compare, MarkedDG.comp_cohomology, assoc _ _ (a.lift.cell x y).link.hom,
      s.diskHistory.over, assoc, h, comp_id, CohomologyCat.strict_cohomology]

private lemma has_reflectionData (x y : FrameRow) :
    ∃ L : CohomologyComparison (k.obj .bare) (s.phasePair.places.C (diskSite x y)),
      L.comparisonMap = s.modelOnHomology x y := by
  have : IsIso (s.compare x y).cohomology :=
    inferInstanceAs (IsIso (MarkedDG.cohomology.map (s.compare x y)))
  apply CohomologyComparison.ofComparisonMap
  · rw [modelOnHomology, CohomologyCat.comp_obj, (a.lift.cell x y).label]
    exact s.compare_obj ..
  · exact CohomologyCat.qff_of_iso _

def view (x y : FrameRow) :
    ComparisonModel (C := k.obj .bare) (diskSite x y) (a.lift.cell x y) where
  dg := s.phasePair.places.C (diskSite x y)
  cohomologyComparison := (s.has_reflectionData x y).choose
  j := s.compare x y
  «over» := (s.has_reflectionData x y).choose_spec.symm.trans (id_comp _).symm

lemma view_mat (x y : FrameRow) :
    (s.view x y).cohomologyComparison.comparisonMap ≫ s.calibration.map
      (boundaryPair x y).signature =
      includeHomology s.phasePair (diskSite x y) := by
  rw [← ComparisonModel.mat]
  exact s.modelOnHomology_comp ..

lemma log_eq (x y : FrameRow) {i j : (diskSite x y).obj} (p : TangleCategory.Hom K i j) :
    ((s.view x y).cohomologyComparison.image c).get p = (s.calibration.movieImage c _).get p := by
  apply ((CohomologyCat.qff_of_iso (includeHomology s.phasePair (diskSite x y))) i j).injective
  rw [enter_log]
  refine ArrowMonoid.tag_inj ?_
  refine (congrArg (fun g => ArrowMonoid.tag
    (g.map (((s.view x y).cohomologyComparison.image c).get p))) (s.view_mat x y).symm).trans ?_
  rw [CohomologyCat.comp_map]
  have q :=
    congrArg (fun b => ArrowMonoid.tag ((s.calibration.map (boundaryPair x y).signature).map b))
    ((s.view x y).cohomologyComparison.read_image c p)
  exact q

lemma doubleOppositeMap
    {x y z w i j : FrameRow} (p : BinaryPlacement (diskSite x y) (diskSite z w) (diskSite i j))
    {f : a.lift.cat x y ⊗ a.lift.cat z w ⟶ a.lift.cat i j}
    (e : (s.phasePair.isLocal .bare).pair (ordinaryBinary p) ≫ s.diskHistory.step i j =
      (s.diskHistory.step x y ⊗ₘ s.diskHistory.step z w) ≫ f) :
    (s.phasePair.places.binaryOp p).markedMap ≫ (s.view i j).j =
      ((s.view x y).j ⊗ₘ (s.view z w).j) ≫ f := by
  change _ ≫ s.compare i j = (s.compare x y ⊗ₘ s.compare z w) ≫ f
  erw [IsLocal.places_two, compare, ← assoc, IsLocal.bareBinary_enter,
    assoc, e, ← assoc, tensorHom_comp_tensorHom]

lemma stacking_square (x y z : FrameRow) :
    (s.phasePair.places.binaryOp (P.stack x y z)).markedMap ≫ (s.view x z).j =
      ((s.view x y).j ⊗ₘ (s.view y z).j) ≫ a.lift.mul x y z :=
  s.doubleOppositeMap _ (by rw [s.preservesPaths]; exact s.diskHistory.square x y z)

private lemma route (x y : FrameRow) :
    ∃ b : Morita.QuasiFunctor (a.realizesOrdinary.comparisonModel x y).dg (s.view x y).dg id,
      b.markedMap ≫ (s.view x y).j = (a.realizesOrdinary.comparisonModel x y).j ∧
      b.markedMap.cohomology ≫ (s.view x y).cohomologyComparison.comparisonMap =
        (a.realizesOrdinary.comparisonModel x y).cohomologyComparison.comparisonMap := by
  obtain ⟨b, t, h⟩ :=
    ComparisonModel.transfer (a.realizesOrdinary.comparisonModel x y) (s.view x y) (𝟙 _)
    (by rw [DGModel.Over, MarkedDG.id_cohomology, id_comp, comp_id])
  exact ⟨b, t.trans (comp_id _), h⟩

def chosenRoute (x y : FrameRow) := (s.route x y).choose

@[reassoc] lemma route_eq (x y : FrameRow) :
    (s.chosenRoute x y).markedMap ≫ (s.view x y).j = (a.realizesOrdinary.comparisonModel x y).j :=
  (s.route x y).choose_spec.1

instance (x y : FrameRow) : IsIso (s.chosenRoute x y).markedMap :=
  have : IsIso ((s.chosenRoute x y).markedMap ≫ (s.view x y).j) := by rw [route_eq]; infer_instance
  IsIso.of_isIso_comp_right _ (s.view x y).j

omit [HasMovieOperations] [IntervalOperations] in
private lemma tensor_cancel {A B C X Y Z K L W : MarkedDG}
    {p : A ⊗ B ⟶ C} {q : X ⊗ Y ⟶ Z} {r : K ⊗ L ⟶ W}
    {a : A ⟶ X} {b : B ⟶ Y} {c : C ⟶ Z}
    {u : A ⟶ K} {v : B ⟶ L} {w : C ⟶ W}
    {f : X ⟶ K} {g : Y ⟶ L} {h : Z ⟶ W} [Mono h]
    (hp : p ≫ w = (u ⊗ₘ v) ≫ r) (hq : q ≫ h = (f ⊗ₘ g) ≫ r)
    (e : a ≫ f = u) (d : b ≫ g = v) (t : c ≫ h = w) :
    p ≫ c = (a ⊗ₘ b) ≫ q := by
  rw [← cancel_mono h, assoc, assoc, hq, ←assoc (a ⊗ₘ b), tensorHom_comp_tensorHom, e, d, t, hp]

lemma route_square (x y z : FrameRow) :
    (a.realizesOrdinary.stack x y z).markedMap ≫ (s.chosenRoute x z).markedMap =
      ((s.chosenRoute x y).markedMap ⊗ₘ (s.chosenRoute y z).markedMap) ≫
        (s.phasePair.places.binaryOp (P.stack x y z)).markedMap :=
  tensor_cancel (a.realizesOrdinary.named_sq x y z) (s.stacking_square x y z)
    (s.route_eq x y) (s.route_eq y z) (s.route_eq x z)

def space : DiskExtension a.history.base where
  categories := s.phasePair.places
  representation x y := s.calibration.movieImage c (diskSite x y)
  diskComparison := s.chosenRoute
  cmpFF x y := (MarkedDG.qff_marked (s.chosenRoute x y)).mp (MarkedDG.qff_of_iso _)
  cmpLog {x y _ _} p :=
    ((a.realizesOrdinary.comparisonModel x y).cohomologyComparison.log c (s.view x y).cohomologyComparison (s.chosenRoute x y)
      (s.route x y).choose_spec.2 p).trans (s.log_eq x y p)
  cmpStack x y z := Classical.choice (MarkedDG.marked_eq.mp (by
    rw [MarkedDG.marked_comp, MarkedDG.marked_comp, MarkedDG.marked_box]
    exact s.route_square x y z))
  unaryPlacementAction := s.calibration.sends c
  binaryPlacementAction := s.calibration.sends₂ c

omit [HasMovieOperations] [IntervalOperations] in
private lemma tensor_transfer {A B C X Y Z : CohomologyCat}
    (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ Z) [IsIso a] [IsIso b] [IsIso c]
    {p : A ⊗ B ⟶ C} {q : X ⊗ Y ⟶ Z}
    (e : p ≫ c = (a ⊗ₘ b) ≫ q) :
    q ≫ inv c = (inv a ⊗ₘ inv b) ≫ p := by
  rw [← cancel_epi (a ⊗ₘ b), ← assoc, ← e, assoc, IsIso.hom_inv_id, comp_id, ← assoc,
    tensorHom_comp_tensorHom, IsIso.hom_inv_id, IsIso.hom_inv_id, tensorHom_id, id_whiskerRight, id_comp]

lemma moves : ReadMoves (s.phasePair.isLocal .bare) V.juxtaposition s.calibration.diskHistory :=
  fun {p q r t i j} d =>
    tensor_transfer (s.calibration.map (boundaryPair p.config q.config).signature)
      (s.calibration.map (boundaryPair r.config t.config).signature)
        (s.calibration.map (boundaryPair i.config j.config).signature)
      (s.calibration.pair (ordinaryBinary d.actual))

abbrev labelComparison (p q : OrderedConfig) :
    GradedComparison.View (a.lift.along OrderedConfig.config).cell p q :=
  s.view p.config q.config

def diskModel : DiskComparison V s.phasePair.places where
  embed p q := a.orderedEnhancement.gradedComparison.read (s.labelComparison p q)
  fullyFaithful p q := a.orderedEnhancement.gradedComparison.read_ff (s.labelComparison p q)
  respectsLayout {p q r t i j} d := a.orderedEnhancement.gradedComparison.read_via d
    (s.labelComparison p q) (s.labelComparison r t) (s.labelComparison i j) (s.phasePair.places.binaryOp d.actual)
    (s.doubleOppositeMap d.actual (a.moves s.moves s.diskHistory d))

end CalibratedModel

end

end OAI.Geometry.Skein.SpatialAlgebra
