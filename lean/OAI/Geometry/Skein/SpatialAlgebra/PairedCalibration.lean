import OAI.Geometry.Skein.CylinderMovie.PlacementNaturality
import OAI.Geometry.Skein.SpatialAlgebra.CalibrationReflection
import OAI.Geometry.Skein.SpatialAlgebra.DiskDensity

/-!
Full faithfulness on the box extends an unphased calibration to a compatible phased calibration.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2} {F G F' G' : GlobalDiagram h}
variable {b : Background h M} {c : Background h N} {x y : DecoratedTangle b}
variable {A B : CylinderAlgebra h} {s : IsLocal F} {t : IsLocal G}

open InverseReflection

variable (A) (r : OrientationChoice)

def identityPlacement (d : r = givenOrientation) (b : Background h M) :
    PhasedTangle.Unary b (InverseReflection.background r b) where
  placements _ := {
    f := id
    preservesOrientation := by subst r; exact ((selfOp b).placements ()).preservesOrientation
    inj := Function.injective_id }
  disjoint_ranges := (selfOp b).disjoint_ranges
  insertRaw a := InverseReflection.raw r (a ())
  pull_insertRaw := (selfOp b).pull_insertRaw
  insertRaw_eq_off := (selfOp b).insertRaw_eq_off
  gauges := (selfOp b).gauges
  gaugeOn := (selfOp b).gaugeOn
  insert a := InverseReflection.act r (a ())
  underlying_insert _ := rfl
  pull_insert := (selfOp b).pull_insert
  insert_eq_off := (selfOp b).insert_eq_off

lemma identityPlacement_unit (d : r = givenOrientation) (b : Background h M) :
    A.unary (identityPlacement r d b) ≫ doubleOppositeMap _ =
      doubleOppositeMap _ ≫ eqToHom (congrArg (fun x : Σ M, Background h M =>
        CohomologyCat.opp.obj (CohomologyCat.opp.obj (A.homologyCategory x.2))) (InverseReflection.background_eq r d b).symm) := by
  subst r
  change CylinderAlgebraAction.unary A (selfOp b) ≫ _ = doubleOppositeMap _ ≫ 𝟙 _
  rw [CylinderAlgebraAction.unary_self, id_comp, comp_id]
  rfl

variable [HasMovieOperations] {K : BallOperations} (k : CylinderModels K)

lemma isInvolutive (h : PhaseMode) : IsInvolutive (k.reflection h) where
  iso b := by
    let m := (k.reflection h).surface b
    have f : CohomologyCat.QuasiFullyFaithful m := k.reflection_ff
    refine f.isIso ⟨fun x y e => ?_, fun y => ⟨decoratedTangleBack b y, rfl⟩⟩
    exact congrArg (decoratedTangleBack b) e
  sq b := by
    refine Eq.trans ?_ (identityPlacement_unit (k.obj h) twiceReversed twiceReversed_eq b)
    refine CohomologyCat.ext (fun _ => rfl) (fun _ _ a => ?_)
    apply congrArg ArrowMonoid.tag
    refine Eq.trans ?_ (doubleOppositeMap_map ((k.obj h).homologyCategory b.opposite.opposite)
      (((k.obj h).send (doubleReflectionOp b)) a)).symm
    exact k.reflection_reflection a

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder CylinderReparam CylinderMovie

variable {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2}
variable {b : Background h M} {c : Background h N} {x y : DecoratedTangle b}
variable {A B : CylinderAlgebra h} {C D : CylinderAlgebra .bare}
variable {S : PhasePair}

open OAI.CategoryTheory.DG.ArrowMonoid OAI.CategoryTheory.DG.ArrowUnit

section
variable (d : PhaseForgetful A C)

private lemma joined {I : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {i j i' j' : I}
    (p : i = i') (q : j = j') (a : A.cohomHom i j) :
    tag (castHom p q a) = tag a := by cases p; cases q; rfl

@[reassoc] lemma forget_unary (f : PhasedTangle.Unary b c) :
    A.unary f ≫ d.surface c =
      d.surface b ≫ C.unary f.forget := by
  refine CohomologyCat.ext (fun x => (applyUnary_forget f x).symm) (fun x y a => ?_)
  rw [CohomologyCat.comp_map, CohomologyCat.comp_map]
  change tag (d.map (A.send f a)) = _
  rw [d.send, joined]
  rfl

lemma tint_trace (j : ObjectPath x y) :
    (d.surface b).arrowUnit (ofIso (A.iso j)) = ofIso (C.iso j.forget) :=
  Units.ext (congrArg tag (d.trace j))

end

structure SatisfiesExtension (A : CylinderAlgebra h) : Prop where
  uniqueExtension : HasUniqueExtension A
  extensionUniqueAfterForgetting {B : CylinderAlgebra h} {C D : CylinderAlgebra .bare}
    (f : AlgebraMap anywhere A B) (g : AlgebraMap anywhere C D)
    (d : PhaseForgetful A C) (e : PhaseForgetful B D)
    (l : ∀ b : Background h diskCylinder,
      fiberMapAt f b ≫ e.surface b =
        d.surface b ≫ fiberMapAt g b.forget)
    {M} (b : Background h M) :
    fiberMapAt f b ≫ e.surface b =
      d.surface b ≫ fiberMapAt g b.forget

namespace PhasePair
variable (S)

abbrev forgetOnHomology (b : Background h M) : (actual (S.globalDiagram h) b).asBimoduleObject ⟶
    (actual (S.globalDiagram .bare) b.forget).asBimoduleObject :=
  (S.phaseForgetful h).surface b

lemma tint_forget (b : Background h M) : S.forgetOnHomology b.forget = 𝟙 _ := by
  change CohomologyCat.Q.map (S.forgetPhaseBackground b.forget) = _
  rw [S.forgetPhaseBackground_forget, CohomologyCat.Q.map_id]
  rfl

variable {S}

lemma forgetDiskEquivalence_dk (d : S.DiskGenerated) (b : Background .lifted diskCylinder)
    (h : Possible b) :
    DGCat.DKEquivalence (S.forgetPhaseBackground b) :=
  (S.forgetPhase.dk_forgetPhase (S.isLocal _) (S.isLocal _) b).mpr
    (d.forgetDiskEquivalence ⟨singleton (diskColor b h)⟩)

lemma forgetDiskEquivalence_ff (d : S.DiskGenerated) (b : Background .lifted diskCylinder) :
    CohomologyCat.QuasiFullyFaithful (S.forgetOnHomology b) :=
  fun x => (dk_on_mat (forgetDiskEquivalence_dk d b ⟨x⟩)).qff x

namespace Reflection
variable (R : S.Reflection)

abbrev inversion (h : PhaseMode) : ReflectedMap (S.globalDiagram h) (S.globalDiagram h) :=
  (R.mirror h).hom

@[reassoc] lemma inversion_tint (b : Background h M) :
    S.forgetOnHomology b ≫ (R.inversion .bare).mirrorAt b.forget =
      (R.inversion h).mirrorAt b ≫ CohomologyCat.opp.map (S.forgetOnHomology b.opposite) := by
  change CohomologyCat.Q.map (S.forgetPhaseBackground b) ≫ CohomologyCat.Q.map
    ((R.mirror .bare).flip b.forget) = _
  rw [← Functor.map_comp, R.flip_forgetPhase, Functor.map_comp]
  rfl

end Reflection
end PhasePair

private lemma full {X Y Z : CohomologyCat} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : CohomologyCat.QuasiFullyFaithful g) (k : CohomologyCat.QuasiFullyFaithful (f ≫ g)) :
      CohomologyCat.QuasiFullyFaithful f := by
  intro x y
  refine (Function.Bijective.of_comp_iff' (h _ _) _).mp ?_
  have n := k x y
  rw [funext (CohomologyCat.comp_map f g)] at n
  exact n

def FullyFaithfulForgetting (d : PhaseForgetful A C) : Prop :=
  ∀ b : Background h diskCylinder, CohomologyCat.QuasiFullyFaithful (d.surface b)

/-- Lift the bare calibration. -/
lemma exists_fullyFaithful_lift_of_forgetting (n : SatisfiesExtension A)
    (g : AlgebraMap anywhere C D) (p : g.FullyFaithfulOnDisks)
    {d : PhaseForgetful A C} {e : PhaseForgetful B D}
    (a : FullyFaithfulForgetting d) (k : FullyFaithfulForgetting e) :
    ∃ f : AlgebraMap anywhere A B, f.FullyFaithfulOnDisks ∧
      ∀ {M} (b : Background h M),
        fiberMapAt f b ≫ e.surface b =
          d.surface b ≫ fiberMapAt g b.forget := by
  choose l ob sq using fun b => (k b).lift_exists
    (d.surface b ≫ fiberMapAt g b.forget) id (fun _ => rfl)
  have u {b c} (r : PhasedTangle.Unary b c) : A.unary r ≫ l c = l b ≫ B.unary r := by
    refine (k c).cancel (fun _ => ?_) ?_
    · rw [CohomologyCat.comp_obj, CohomologyCat.comp_obj, ob, ob]; rfl
    · rw [assoc, sq, forget_unary_assoc, g.unary_surface trivial trivial, assoc, forget_unary,
        ← assoc (l b), sq, assoc]

  have t {b} {x y : DecoratedTangle b} (j : ObjectPath x y) :
      (l b).arrowUnit (ofIso (A.iso j)) = ofIso (B.iso j) := by
    refine (k b).arrowUnit_inj ((l b).representsIso (representsIso_ofIso _)) ?_ ?_
    · rw [ob]; exact representsIso_ofIso _
    · rw [← CohomologyCat.comp_arrowUnit, sq, CohomologyCat.comp_arrowUnit, tint_trace, tint_trace]
      exact g.tone_iso _ _
  obtain ⟨m, z⟩ := exists_diskMap l (fun b => congrFun (ob b)) u t
  obtain ⟨f, w, _⟩ := n.uniqueExtension m
  have i (b : Background _ diskCylinder) : fiberMapAt f b = l b :=
    Eq.trans (congrArg (fun f => f.surface (b := b) rfl) w) (z b)
  refine ⟨f, fun b => full (k b) ?_, n.extensionUniqueAfterForgetting f g d e
    (fun b => by rw [i,sq])⟩
  change CohomologyCat.QuasiFullyFaithful (fiberMapAt f b ≫ _)
  rw [i, sq]
  exact (a b).comp (p _)

variable [HasMovieOperations] {K : BallOperations} (k : CylinderModels K)

private lemma tint_on_dim (x y : DecoratedTangle b) (a : (k.obj .bare).Hom x.forget y.forget) :
    (k.phaseForgetful .bare).map a = a := by
  induction a using (k.skeinPresentation .bare).induction with
  | release m =>
    have e : forgetPhaseMovie m = m :=
      Subtype.ext (BallGerm.GermDiagram.ext (Field.ext rfl (m.property.1.bare rfl).symm) rfl)
    rw [← k.forgetPhaseMovie, e]
  | zero => exact map_zero _
  | add => rw [map_add]; exact congrArg₂ (· + ·) ‹_› ‹_›
  | smul => rw [map_smul]; exact congrArg (_ • ·) ‹_›

lemma tint_dim (b : Background h M) :
    (k.phaseForgetful .bare).surface b.forget = 𝟙 _ := by
  refine CohomologyCat.ext (fun x => DecoratedTangle.unphased_ext rfl) ?_
  intro x y
  obtain ⟨w, rfl⟩ : ∃ w : DecoratedTangle b.forget, w.forget = x :=
    ⟨x, DecoratedTangle.unphased_ext rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z : DecoratedTangle b.forget, z.forget = y :=
    ⟨y, DecoratedTangle.unphased_ext rfl⟩
  intro a
  exact congrArg tag (tint_on_dim k w z a)

@[reassoc] lemma cylinderReflection_tint (b : Background h M) :
    (k.phaseForgetful h).surface b ≫ (k.reflection .bare).surface b.forget =
      (k.reflection h).surface b ≫ CohomologyCat.opp.map
        ((k.phaseForgetful h).surface b.opposite) :=
  CohomologyCat.ext (fun _ => rfl) (fun _ _ a => by
    rw [CohomologyCat.comp_map, CohomologyCat.comp_map]
    change tag (CategoryTheory.BigradedDG.Morita.opposite _ ((k.reflection .bare).map
          ((k.phaseForgetful h).map a))) = _
    rw [k.reflection_phaseForgetful]
    rfl)

variable (R : S.Reflection)

abbrev Compatible
    (r : CalibrationMap (k.obj .bare) (S.isLocal .bare))
    (s : CalibrationMap (k.obj h) (S.isLocal h)) :=
  ∀ {M} (b : Background h M), s.fiberMap b ≫ S.forgetOnHomology b =
    (k.phaseForgetful h).surface b ≫ r.fiberMap b.forget

lemma compatible_bare (r : CalibrationMap (k.obj .bare) (S.isLocal .bare)) :
    Compatible k r r := by
  intro M b
  obtain ⟨b, rfl⟩ : ∃ c : Background .bare M, c.forget = b :=
    ⟨b, Background.unphased_ext rfl⟩
  rw [S.tint_forget, tint_dim, id_comp, comp_id]
  rfl

variable (r : CalibrationMap (k.obj .bare) (S.isLocal .bare))

open ReflectedCalibration in
lemma commutesWithReflection_lit (n : SatisfiesExtension (k.obj .lifted)) (d : S.DiskGenerated)
    (w : CommutesWithReflection (k.reflection .bare) r r (R.inversion .bare))
    (s : CalibrationMap (k.obj .lifted) (S.isLocal .lifted)) (p : Compatible k r s) :
    CommutesWithReflection (k.reflection .lifted) s s (R.inversion .lifted) := by
  let g := k.reflection .lifted
  let u := R.inversion .lifted
  obtain ⟨f, z⟩ := flourish (B := (S.isLocal .lifted).cylinderAlgebra)
    (reflectedMap g s u) (strike_obj g s u) (unary g s u) (trace g s u (S.isLocal .lifted))
  have e : f = s.cylinderMap := by
    refine HasUniqueExtension.local_ext n.uniqueExtension
      (fun b => (PhasePair.forgetDiskEquivalence_ff d b).cancel (fun _ => rfl) ?_)
    change fiberMapAt f b ≫ _ = s.fiberMap b ≫ _
    erw [z, p, ← cancel_mono ((R.inversion .bare).mirrorAt b.forget), assoc,
      R.inversion_tint, strike_mirror_assoc, assoc, w,
      cylinderReflection_tint_assoc, ← Functor.map_comp, p, Functor.map_comp]
    rfl
  intro M b
  change fiberMapAt s.cylinderMap b ≫ _ = _
  rw [← e, z]
  exact strike_mirror g s u b

structure CompatibleCalibrations where
  phased : CalibrationMap (k.obj .lifted) (S.isLocal .lifted)
  dim : Compatible k r phased
  mirror : CommutesWithReflection (k.reflection .lifted) phased phased (R.inversion .lifted)
  bare : CommutesWithReflection (k.reflection .bare) r r (R.inversion .bare)

lemma compatibleCalibrations (n : SatisfiesExtension (k.obj .lifted)) (d : S.DiskGenerated)
    (a : FullyFaithfulForgetting (k.phaseForgetful .lifted))
    (w : CommutesWithReflection (k.reflection .bare) r r (R.inversion .bare)) :
    Nonempty (CompatibleCalibrations k R r) := by
  obtain ⟨f, z, t⟩ := exists_fullyFaithful_lift_of_forgetting n r.cylinderMap r.fullyFaithfulOnDisks a
    (e := S.phaseForgetful .lifted) (PhasePair.forgetDiskEquivalence_ff d)
  exact ⟨⟨⟨f, z⟩, t, commutesWithReflection_lit k R r n d w ⟨f, z⟩ t, w⟩⟩

namespace CompatibleCalibrations
variable {k R r} (i : CompatibleCalibrations k R r)

def calibrationAt : (h : PhaseMode) → CalibrationMap (k.obj h) (S.isLocal h)
  | .bare => r
  | .lifted => i.phased

lemma compat (h : PhaseMode) : Compatible k r (i.calibrationAt h) := by
  cases h
  · exact compatible_bare k r
  · exact i.dim

lemma prismAction (h : PhaseMode) :
    CommutesWithReflection (k.reflection h) (i.calibrationAt h) (i.calibrationAt h)
      (R.inversion h) := by
  cases h
  · exact i.bare
  · exact i.mirror

omit [HasMovieOperations] in
private lemma cylinderReflection_compat
    (r : Reflection A) (s : Reflection B) (f : AlgebraMap anywhere A B)
    (sq : fiberMapAt f b ≫ s.surface b =
      r.surface b ≫ CohomologyCat.opp.map (fiberMapAt f b.opposite))
    (a : A.Hom x y) :
    f.map trivial (r.map a) = s.map (f.map trivial a) := by
  have z := congrArg (fun g => tag (g.map a)) sq.symm
  rw [CohomologyCat.comp_map, CohomologyCat.comp_map] at z
  have t := tag_inj z
  exact t

def calibration : Calibration k R where
  forward h := (i.calibrationAt h).cylinderMap
  fullyFaithfulOnDisks h := (i.calibrationAt h).fullyFaithfulOnDisks
  cylinderReflection {h _ b} _ _ := cylinderReflection_compat (k.reflection h) (R.cylinderReflection h) _ (i.prismAction h b)
  dim {h _ b} _ _ a :=
    tag_inj (congrArg (fun f => tag (f.map a)) (i.compat h b).symm)

end CompatibleCalibrations

end

end OAI.Geometry.Skein.SpatialAlgebra
