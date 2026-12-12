import OAI.Geometry.ExoticSphere.Holonomy.LabelNaturality

/-!
Compatibility with reflection, phase erasure, and endpoint evaluation assembles the matrix
comparison on signed and unsigned disks.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
set_option maxHeartbeats 25000
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

include s

lemma axial (a : PlacedLabels .lifted diskContext) :
    (reflectOnDisk R .lifted).obj ((t.realize .lifted).obj a) =
      (t.realize .lifted).obj (a.push active_flip) :=
  congrFun (congrArg MarkedDG.Hom.obj (s.diskCompatibility .lifted).flip.symm) a

lemma raw_intertwines (a b : PlacedLabels h diskContext) (g : (t.diskCategory h).cohomology a b) :
    Intertwines (signedWords a).actual (signedWords b).actual (s.matrix a b g) :=
  (s.preservesVacuum h).intertwines (i := a) (j := b) g

section
variable (a b : PlacedLabels .lifted diskContext) (g : (t.diskCategory .lifted).cohomology a b)

lemma eval_reflected :
    s.matrix (a.push active_flip) (b.push active_flip) (mapClass t active_flip a b g) =
      P.reversal.reflection.transform (s.matrix a b g) (s.raw_intertwines a b g) := by
  refine Eq.trans ?_ (P.reversal.matrix_reflect (s.realizes_actual_word a)
      (s.realizes_actual_word b) ((t.realize .lifted).map (i := a) (j := b) g))
  apply Matrix.ext
  intro i j
  refine s.on_axis (mapClass t active_flip a b g) ((s.realizes_actual_word a).reflect R)
    ((s.realizes_actual_word b).reflect R)
    _ (s.axial a) (s.axial b)
    (Equiv.refl _) (Equiv.refl _) (flipped_points _ _) (flipped_points _ _) ?_ i j

  refine (post_tag ((t.X .lifted).map active_flip) (t.realize .lifted) (a := a) (b := b) g).trans ?_
  rw [(s.diskCompatibility .lifted).flip]
  exact side_tag (t.realize .lifted) (R.one _) (a := a) (b := b) g

lemma eval_turning :
    s.mapMatrix C active_flip a b g = s.adjustedMatrix C a b g := by
  have e := turn_send C a.s b.s (flipped_signs a) (flipped_signs b)
    (s.matrix (a.push active_flip) (b.push active_flip) (mapClass t active_flip a b g))
  refine e.trans ?_
  rw [s.eval_reflected]
  exact C.motionCompatible (signedWords a) (signedWords b) _ (s.raw_intertwines a b g)

end

lemma erased_wire (a : PlacedLabels .lifted diskContext) :
    ((t.realize .lifted).obj a).forget =
      (t.realize .bare).obj (erasePlacement a) := by
  rw [← s.erase_label a]
  exact congrArg (fun f => MarkedDG.Hom.obj f a) s.erase.symm

omit s in
lemma erased_points (a : PlacedLabels .lifted diskContext) :
    points (P.readers .bare).points (erasePlacement a) =
      points (P.readers .lifted).points a := by
  funext z
  obtain ⟨i, j, rfl⟩ := a.s.orderedBlocks.covers z
  refine (locus_pin (P.readers .bare).points (erasePlacement a) (erasePlacement a).s.orderedBlocks i
      j).trans ?_
  rw [points, locus_pin, ← P.compatibleErasure.pts]
  rfl

variable (a b : PlacedLabels .lifted diskContext) (g : (t.diskCategory .lifted).cohomology a b)

lemma erased_raw (g' : (t.diskCategory .bare).cohomology (erasePlacement a) (erasePlacement b))
    (tag : ArrowMonoid.tag g' = ArrowMonoid.tag (A := (t.diskCategory .bare).underlying)
      (i := (t.erase.app diskContext).obj a) (j := (t.erase.app diskContext).obj b)
      (mapH ((t.erase.app diskContext).map a b) g)) :
    s.matrix (erasePlacement a) (erasePlacement b) g' = s.matrix a b g := by
  refine Eq.trans ?_ (P.compatibleErasure.matrix_erase (s.realizes_actual_word a)
      (s.realizes_actual_word b)
    ((t.realize .lifted).map (i := a) (j := b) g))
  apply Matrix.ext
  intro i j
  refine s.on_axis g' (s.realizes_actual_word a).forgetPhase (s.realizes_actual_word b).forgetPhase
    _
    (s.erased_wire a) (s.erased_wire b) (Equiv.refl _) (Equiv.refl _)
    (erased_points a) (erased_points b) ?_ i j
  rw [tag, post_tag, s.erase]
  exact side_tag (t.realize .lifted) (d.forgetPhase _) (a := a) (b := b) g

lemma erased_entry {a' b' : PlacedLabels .bare diskContext}
    (ha : erasePlacement a = a') (hb : erasePlacement b = b')
      (g' : (t.diskCategory .bare).cohomology a' b')
    (tag : ArrowMonoid.tag g' = ArrowMonoid.tag (A := (t.diskCategory .bare).underlying)
      (i := (t.erase.app diskContext).obj a) (j := (t.erase.app diskContext).obj b)
      (mapH ((t.erase.app diskContext).map a b) g))
    (i : (label a).cols) (j : (label b).cols) :
    s.adjustedMatrix C a' b' g'
        ((diskPalette .bare).transportIndex (x := diskMarking.one) (congrArg label hb) j)
        ((diskPalette .bare).transportIndex (x := diskMarking.one) (congrArg label ha) i) =
      s.adjustedMatrix C a b g j i := by
  cases ha; cases hb
  have e :
      s.adjustedMatrix C (erasePlacement a) (erasePlacement b) g' = s.adjustedMatrix C a b g := by

    unfold adjustedMatrix
    rw [s.erased_raw a b g g' tag]
    exact C.erase (signedWords a) (signedWords b) _
  rw [e]
  rfl

end ModelLaws
end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

lemma via_h {A D : MarkedDG} (f k : A ⟶ D)
    (p : ∀ a, Morita.CohomologyIso D.dg (f.obj a) (k.obj a))
    (e : MarkedDG.Comparison f k (fun a => ArrowUnit.ofIso (p a)))
    {a b : A.Obj} (g : A.dg.cohomHom a b) :
    k.map g ⋄ (p a).val = (p b).val ⋄ f.map g := by
  apply ArrowMonoid.tag_inj
  rw [ArrowMonoid.tag_mul, ArrowMonoid.tag_mul]
  exact e.natural (ArrowMonoid.represents_tag g)

open unitInterval

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

include s

lemma realizes_motion (a : PlacedLabels h intervalContext) (τ : I) :
    RealizesWord disk (signedWords a).actual (points (P.readers h).points
        (a.push (active_evaluation τ)))
      (objectAtTime (t.realize h) a τ) :=
  s.realizes_layout (a.push (active_evaluation τ)) (push_noReflections a _
      (through_noReflections τ))
    (a.s.wordPattern (signs a))

abbrev motionTransport (a : PlacedLabels h intervalContext) :=
  l h (objectAtTime (t.realize h) a) ((s.diskCompatibility h).smoothMotion a)

lemma transport_matrix_eq_one (a : PlacedLabels h intervalContext) :
    (P.readers h).matrix (s.realizes_motion a 0) (s.realizes_motion a 1) (s.motionTransport a).val =
      1 :=
  (P.readers h).motion (s.realizes_motion a) (continuous_points _ _)
    ((s.diskCompatibility h).smoothMotion a)

variable (a b : PlacedLabels h intervalContext)
  (g : (t.surfaceCategory h intervalContext).cohomology a b)

abbrev slice (τ : I) :=
  (realizationAtTime (t.realize h) τ).map (i := a) (j := b) g

lemma raw_parade (τ : I) :
    s.matrix (a.push (active_evaluation τ)) (b.push (active_evaluation τ))
        (mapClass t (active_evaluation τ) a b g) =
      (P.readers h).matrix (s.realizes_motion a τ) (s.realizes_motion b τ) (slice a b g τ) := by
  apply Matrix.ext
  intro i j
  exact s.on_axis (a := a.push (active_evaluation τ)) (b := b.push (active_evaluation τ))
    _ (s.realizes_motion a τ) (s.realizes_motion b τ) (slice a b g τ)
    rfl rfl (Equiv.refl _) (Equiv.refl _) rfl rfl
    (post_tag ((t.X h).map (active_evaluation τ)) (t.realize h) (a := a) (b := b) g) i j

lemma matrix_at_endpoints :
    (P.readers h).matrix (s.realizes_motion a 0) (s.realizes_motion b 0) (slice a b g 0) =
      (P.readers h).matrix (s.realizes_motion a 1) (s.realizes_motion b 1) (slice a b g 1) := by
  have e : slice a b g 1 ⋄ (s.motionTransport a).val = (s.motionTransport b).val ⋄ slice a b g 0 :=
    via_h (realizationAtTime (t.realize h) 0) (realizationAtTime (t.realize h) 1)
      (s.motionTransport (h := h)) (s.diskCompatibility h).via (a := a) (b := b) g
  have eq := congrArg ((P.readers h).matrix (s.realizes_motion a 0) (s.realizes_motion b 1)) e.symm

  rw [(P.readers h).toStrandRepresentation.zoom_mul _ (s.realizes_motion b 0),
    (P.readers h).toStrandRepresentation.zoom_mul _ (s.realizes_motion a 1),
    s.transport_matrix_eq_one, s.transport_matrix_eq_one, Matrix.one_mul, Matrix.mul_one] at eq
  exact eq

lemma evaluation_at_endpoints :
    s.mapMatrix C (active_evaluation 0) a b g = s.mapMatrix C (active_evaluation 1) a b g := by
  rw [s.mapMatrix_of_noReflections C _ (through_noReflections 0), s.mapMatrix_of_noReflections C _
      (through_noReflections 1),
    s.raw_parade, s.raw_parade, s.matrix_at_endpoints]

end ModelLaws
end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

open Disk.MatrixEntries HeightDecomposition Disk.MatrixEntries.Interval
set_option maxHeartbeats 30000

lemma labelFunctor_up {g : Bool} {a b : AtlasContexts diskAtlas g} (f : a ⟶ b) (i : Slot a) :
    slotMap f i = (slotMap ((includeContexts diskAtlas_decomposable g).map f) i).map id :=
  (((includeAtlas diskAtlas_decomposable g).strictOnSlots.slotMaps f i).trans
      (congrFun Option.map_id _)).symm.trans
    (congrFun Option.map_id _).symm

def diskLabelFunctor (h : PhaseMode) : LabelFunctor h diskInclusion where
  preservesCuts := atlasInclusion diskAtlas_decomposable
  noReflections_or_phased f := .inl (noReflectionsUp diskAtlas_decomposable f)
  slotMap _ := id
  labelFunctor := labelFunctor_up

def reflectionsLine : LabelFunctor .lifted reflections where
  preservesCuts := reflection_preservesCuts
  noReflections_or_phased _ := .inr rfl
  slotMap _ := id
  labelFunctor f i :=
    (reflectedArrow_wire diskReflections (ReflectionContexts.arrow f) (ReflectionContexts.flip f) i).symm.trans
      (labelFunctor_up ((allowFlip diskReflections).map f) i)

lemma reversed :
    reflections.map ((turn diskReflections).app Interval.diskPoint) = reflectDisk :=
  congrArg ((includeContexts diskAtlas_decomposable true).map)
    (allowFlip_turn diskReflections Interval.diskPoint)

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

lemma testAtZero (a b : PlacedLabels h DiskComparison.intervalContext)
    (g : (t.surfaceCategory h DiskComparison.intervalContext).cohomology a b) :
    LabelFunctor.test (s.adjustedLabel C h) (active_evaluation 0) a b g =
      LabelFunctor.test (s.adjustedLabel C h) (active_evaluation 1) a b g := by
  rw [s.test, s.test, s.evaluation_at_endpoints]

lemma test_eq_eval {f : diskContext ⟶ diskContext} (hf : Active f) (e : f = reflectDisk)
    (a b : PlacedLabels .lifted diskContext) (g : (t.diskCategory .lifted).cohomology a b) :
    LabelFunctor.test (s.adjustedLabel C .lifted) hf a b g = LabelFunctor.eval
      (s.adjustedLabel C .lifted) a b g := by
  cases e
  rw [s.test, s.eval_turning, s.eval_adjustedLabel]

lemma paired_test :
    LabelFunctor.TensorCompatible (s.adjustedLabel C h) diskOperations.cut
      diskOperations.stack := by
  intro a b g u v e
  rw [s.test, s.eval_adjustedLabel, s.eval_adjustedLabel]
  exact s.pairing_on_stack C a b g u v e

lemma disk_comparison (h : PhaseMode) :
    Disk.MatrixEntries.Generators ((diskLabelFunctor h).realization (k := diskMarking.one)
        (t := t) diskMarking.slot (s.adjustedLabel C h)) := by
  refine diskBinary (c := diskMarking.cut) (hm := diskMarking.stack)
    ((s.segal h).pull (diskLabelFunctor h).preservesCuts) ?_ ?_
  · apply LabelFunctor.compatible_of_test_eq
    exact s.testAtZero (h := h) C
  · apply LabelFunctor.preserves_pairing
    exact s.paired_test (h := h) C

lemma reflection_comparison :
    Disk.MatrixEntries.Generators (reflectionsLine.realization (k := reflectedDisk.one)
        (t := t) reflectedDisk.slot (s.adjustedLabel C .lifted)) := by
  refine reflectedBinary (c := reflectedDisk.cut) (hm := reflectedDisk.stack)
    ((s.segal .lifted).pull reflectionsLine.preservesCuts) ?_ ?_ ?_
  · apply LabelFunctor.compatible_of_test_eq
    exact s.testAtZero (h := .lifted) C
  · apply LabelFunctor.fixed
    exact s.test_eq_eval C (reflectionsLine.preservesCuts.active (active_turn _ Interval.diskPoint))
      reversed
  · apply LabelFunctor.preserves_pairing
    exact s.paired_test (h := .lifted) C

def diskLabeling (h : PhaseMode) :
    (diskPalette h).ScalarRealization (t.diskRestriction h) :=
  (s.disk_comparison C h).matrixRepresentation

lemma disk_bijectiveOnHoms (h : PhaseMode) (a b : PlacedLabels h diskContext) :
    (s.diskLabeling C h).FullyFaithful (x := diskMarking.one) a b :=
  (diskLabelFunctor h).bijectiveOnHoms (k := diskMarking.one) (t := t) diskMarking.slot
    (s.adjustedLabel C h) (s.disk_comparison C h) a b

lemma disk_read_eq_eval (a b : PlacedLabels h diskContext) (g : (t.diskCategory h).cohomology a b) :
    (s.diskLabeling C h).read (x := diskMarking.one) (s := a) (t := b) g =
      s.adjustedMatrix C a b g :=
  ((diskLabelFunctor h).read_eq_eval (k := diskMarking.one) (t := t) diskMarking.slot
      (s.adjustedLabel C h)
    (s.disk_comparison C h) a b g).trans (s.eval_adjustedLabel C a b g)

def reflectionContextsRiddle :
    (JetRealization.diskMatrixLabels (ReflectionContexts diskReflections)).ScalarRealization
      t.reflectedDiagram :=
  (s.reflection_comparison C).matrixRepresentation

lemma reflectionContextsClear (a b : PlacedLabels .lifted diskContext) :
    (s.reflectionContextsRiddle C).FullyFaithful (x := reflectedDisk.one) a b :=
  reflectionsLine.bijectiveOnHoms (k := reflectedDisk.one) (t := t) reflectedDisk.slot
    (s.adjustedLabel C .lifted) (s.reflection_comparison C) a b

lemma reflectionContextsRead (a b : PlacedLabels .lifted diskContext)
    (g : (t.diskCategory .lifted).cohomology a b) :
    (s.reflectionContextsRiddle C).read (x := reflectedDisk.one) (s := a) (t := b) g =
      s.adjustedMatrix C a b g :=
  (reflectionsLine.read_eq_eval (k := reflectedDisk.one) (t := t) reflectedDisk.slot
      (s.adjustedLabel C .lifted)
    (s.reflection_comparison C) a b g).trans (s.eval_adjustedLabel C a b g)

end ModelLaws
end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

/-! ## Frame for disk -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

set_option maxHeartbeats 30000

private abbrev reflectionPalette :=
  JetRealization.diskMatrixLabels (ReflectionContexts diskReflections)

section
variable {a b : LabelledWord .lifted (Slot reflectedDisk.one)}

lemma cast_column (e : a = b) {w} (aw : a.w = w) (bw : b.w = w) (i : a.cols) :
    Word.castCol bw (reflectionPalette.transportIndex (x := reflectedDisk.one) e i) =
      Word.castCol aw i := by
  cases e
  rfl

end

private lemma wireTransport_fuse {X Y : MarkedDG} (K : X ⟶ Y) (ff : MarkedDG.QuasiFullyFaithful K)
    (a b : X.Obj) {x y : Y.Obj}
    (u : Morita.CohomologyIso Y.dg x y) (ea : K.obj a = x) (eb : K.obj b = y) :
    ∃ v : Morita.CohomologyIso X.dg a b, K.arrowUnit (ArrowUnit.ofIso v) = ArrowUnit.ofIso u := by
  cases ea; cases eb
  obtain ⟨_, ⟨v, rfl⟩, e⟩ := ff.arrowUnit_surj (ArrowUnit.representsIso_ofIso u)
  exact ⟨v, e⟩

lemma west_side_eq_wordPlacement (u v : JetRealization.PhasedWord) :
    west (PairedLabels.side u v) = wordPlacement u :=
  (PairedLabels.west u v).eq

lemma east_side_eq_wordPlacement (u v : JetRealization.PhasedWord) :
    east (PairedLabels.side u v) = wordPlacement v :=
  (PairedLabels.east u v).eq

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

include s

lemma obj_stack (u v : JetRealization.PhasedWord) :
    (t.realize .lifted).obj (stack (PairedLabels.side u v)) =
      (stackingOperation P.constraints models.annulus .lifted).obj
        ((P.diskModels .lifted).words.obj u) ((P.diskModels .lifted).words.obj v) := by
  rw [← s.splitPlacement_wire, west_side_eq_wordPlacement, east_side_eq_wordPlacement, s.wordPlacement_obj, s.wordPlacement_obj,
      pair_disk R]

lemma stackWitness_found (u v : JetRealization.PhasedWord) :
    ∃ f : (t.diskCategory .lifted).Iso (stack (PairedLabels.side u v)) (wordPlacement (u.append v)),
      (t.realize .lifted).arrowUnit (ArrowUnit.ofIso f) = ArrowUnit.ofIso
        ((P.diskModels .lifted).tensorIso.app u v) :=
  wireTransport_fuse (t.realize .lifted) (s.diskCompatibility .lifted).ff _ _
    ((P.diskModels .lifted).tensorIso.app u v)
    (s.obj_stack u v) (s.wordPlacement_obj .lifted (u.append v))

def stackWitness (u v : JetRealization.PhasedWord) :=
  (s.stackWitness_found u v).choose

lemma map_concatenation_iso (u v : JetRealization.PhasedWord) :
    (t.realize .lifted).arrowUnit (ArrowUnit.ofIso (s.stackWitness u v)) =
      ArrowUnit.ofIso ((P.diskModels .lifted).tensorIso.app u v) :=
  (s.stackWitness_found u v).choose_spec

lemma map_concatenation_class (u v : JetRealization.PhasedWord) :
    (t.realize .lifted).monoidMap (ArrowMonoid.tag (s.stackWitness u v).val) =
      ArrowMonoid.tag ((P.diskModels .lifted).tensorIso.app u v).val :=
  congrArg Units.val (s.map_concatenation_iso u v)

lemma concatenation_matrix (u v : JetRealization.PhasedWord)
    (e : label (stack (PairedLabels.side u v)) = label (wordPlacement (u.append v)))
    (i j : (label (stack (PairedLabels.side u v))).cols) [inst : Decidable (j = i)] :
    s.adjustedMatrix C (stack (PairedLabels.side u v)) (wordPlacement (u.append v))
      (s.stackWitness u v).val
        (reflectionPalette.transportIndex (x := reflectedDisk.one) e j) i =
      if j = i then 1 else 0 := by
  refine (s.eval_of_representative C (PairedLabels.direct u v).stack
      (wordPlacement_direct (u.append v)) (s.stackWitness u v).val
    (PairedLabels.stackFull u v) (coversWord (u.append v))
    ((P.readers .lifted).stack u v) ((P.readers .lifted).realizesWord (u.append v))
    ((P.diskModels .lifted).tensorIso.app u v).val
    (s.obj_stack u v) (s.wordPlacement_obj .lifted (u.append v)) (PairedLabels.locus_stack u v _ _)
    (locus_wordPlacement _ _ _) (s.map_concatenation_class u v) _ _).trans ?_
  rw [(P.readers .lifted).fuse,
    cast_column e (direct_word (PairedLabels.direct u v).stack (PairedLabels.stackFull u v)) _ j,
    Matrix.one_apply]
  simp

omit s in
lemma diskLabel_mark :
    wordPlacement Word.nil = reflectedDisk.blankObj t.reflectedDiagram := by
  let a : PlacedLabels .lifted diskOperations.zero :=
    (t.reflectedDiagram.unit reflectedDisk.empty_slots).inv.obj ()
  have eq : PlacedLabels.root (DiskWords.nil .lifted) = a :=
    (PlacedLabels.barren_eq diskOperations.empty_slots _).trans (PlacedLabels.barren_eq diskOperations.empty_slots _).symm
  exact wordPlacement_diskLabel.trans (congrArg (fun z => z.push diskOperations.active_unit) eq)

def marks : reflectedDisk.Marks t.reflectedDiagram where
  atWord := wordPlacement
  at_empty := diskLabel_mark
  side := PairedLabels.side
  pair u v := Prod.ext (west_side_eq_wordPlacement u v) (east_side_eq_wordPlacement u v)
  appendIso := s.stackWitness

lemma labels_compatible :
    reflectedDisk.PreservesLabels (s.reflectionContextsRiddle C) s.marks where
  single u := label_wordPlacement u reflectedDisk.slot.default
  double u v := (PairedLabels.label_side u v).trans (reflectionPalette_drum u v)
  stitch u v e i j := by
    erw [s.reflectionContextsRead C (stack (PairedLabels.side u v)) (wordPlacement (u.append v))]
    exact s.concatenation_matrix C u v e i j (inst := Classical.propDecidable _)

lemma matrixOnWords {u v : JetRealization.PhasedWord}
    (f : (t.diskCategory .lifted).cohomology (wordPlacement u) (wordPlacement v))
    (g : (P.diskModels .lifted).words.hom R u v)
    (e : (t.realize .lifted).monoidMap (ArrowMonoid.tag f) = ArrowMonoid.tag g)
    (gu : reflectedDisk.single u = label (wordPlacement u)) (gv : reflectedDisk.single v =
        label (wordPlacement v))
    (i : u.cols) (j : v.cols) :
    s.adjustedMatrix C (wordPlacement u) (wordPlacement v) f
        (reflectionPalette.transportIndex (x := reflectedDisk.one) gv j)
          (reflectionPalette.transportIndex (x := reflectedDisk.one) gu i) =
      (P.diskModels .lifted).matrices.map g j i := by
  refine (s.eval_of_representative C (wordPlacement_direct u) (wordPlacement_direct v) f
      (coversWord u) (coversWord v)
    ((P.readers .lifted).realizesWord u) ((P.readers .lifted).realizesWord v) g
    (s.wordPlacement_obj .lifted u) (s.wordPlacement_obj .lifted v)
    (locus_wordPlacement _ _ _) (locus_wordPlacement _ _ _) e _ _).trans ?_
  rw [(P.readers .lifted).seed_zoom,
    cast_column gv (w := v) rfl, cast_column gu (w := u) rfl]
  rfl

private def CommutesWithStacking {X Y : DGCat} {A : MarkedDG}
    (f : X ⟶ Y ⊗ Y) (K : Y.marked ⟶ A)
    (μ : A ⊗ A ⟶ A) (g : X ⟶ Y) : Prop :=
  MarkedDG.strict f ≫ (K ⊗ₘ K) ≫ μ = MarkedDG.strict g ≫ K

private lemma surfaceContextsChord :
    CommutesWithStacking ((t.X .lifted).split diskOperations.cut) (t.realize .lifted)
      (JetRealization.DiskOperations.multiply (core P))
        ((t.X .lifted).map diskOperations.stack) := by
  have μ :
      JetRealization.DiskOperations.multiply (core P) =
        (R.binaryOp (diskPair.two R .lifted)).markedMap :=
    congrArg (fun x => (R.binaryOp x).markedMap) (pair_disk R P.constraints .lifted)
  rw [μ]
  exact (s.diskCompatibility .lifted).pair

private lemma reflectionContextsChord :
    CommutesWithStacking (A := (JetRealization.DiskOperations.annularCategory
          (core P)).underlying.indexed)
      (t.reflectedDiagram.split reflectedDisk.cut) (t.realize .lifted)
        (JetRealization.DiskOperations.multiply (core P))
        (t.reflectedDiagram.map reflectedDisk.stack) :=
  s.surfaceContextsChord

def frame : reflectedDisk.DiskDiagram (core P) t.reflectedDiagram where
  segal := (s.segal .lifted).pull reflection_preservesCuts
  marks := s.marks
  scalarRealization := s.reflectionContextsRiddle C
  clear := s.reflectionContextsClear C
  preservesLabels := s.labels_compatible C
  K := t.realize .lifted
  ff := (s.diskCompatibility .lifted).ff
  pair := s.reflectionContextsChord
  obj := s.wordPlacement_obj .lifted
  maps_appendIso := s.map_concatenation_iso
  read {u v} f g e i j := by
    erw [s.reflectionContextsRead C (wordPlacement u) (wordPlacement v)]
    exact (s.matrixOnWords C f g e _ _ i j).symm

end ModelLaws
end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy.DiskComparison

open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.RepresentationTheory.Graded
open Skein.EnhancedSewing AnnularWords OAI.CategoryTheory.GroupoidCoefficients
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {x y z : SurfaceContexts}

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

set_option maxHeartbeats 30000

def matrixComparison : MatrixComparison P t where
  labelRule := s.diskLabeling C
  label_labelRule _ := rfl
  bijectiveOnHoms := s.disk_bijectiveOnHoms C
  motionInvariant h := (s.preservesVacuum h).degreeBound
  erased_key a := congrArg label (s.erase_label a).symm
  erased {a b} u i j := by
    rw [s.disk_read_eq_eval C, s.disk_read_eq_eval C]
    exact s.erased_entry C a b u (s.erase_label a).symm (s.erase_label b).symm _ rfl i j
  frame := s.frame C
  realization_agrees := rfl
  frame_label _ := rfl
  same_key _ := rfl
  same {a b} u i j := by
    erw [s.reflectionContextsRead C a b, s.disk_read_eq_eval C]
    rfl
  labelRule_word c _ r := direct_word c r
  realizesWord c _ r := s.realizes_layout _ c r
  agreesWithReader c e _ _ r w g j i := by
    rw [s.disk_read_eq_eval C]
    exact (s.eval_of_representative C c e g r w (s.realizes_layout _ c r)
        (s.realizes_layout _ e w) _
      rfl rfl rfl rfl rfl j i).symm

end ModelLaws
end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere
