import OAI.Geometry.ExoticSphere.Holonomy.CentersAndFusion
import OAI.Geometry.ExoticSphere.Holonomy.GeneratedLabels

/-!
Corrected matrices agree across placements and respect the interleaving of columns induced by a
binary cut.
-/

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

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}

structure MarkedContexts (h : PhaseMode) where
  diagram : SplitDiagram SurfaceContexts DGCat
  mark : PlacedLabels.labelDiagram h ⟶ (SplitDiagram.objects _).obj diagram

namespace MarkedContexts
variable (s : MarkedContexts h)

def X : SplitDiagram SurfaceContexts DGCat :=
  s.diagram.relabel s.mark

end MarkedContexts

structure ModelComparison (R : PhasedCategories) where
  markedContexts : ∀ h, MarkedContexts h
  realize : ∀ h, DiskRealization R h (markedContexts h).X
  erase : (markedContexts .lifted).X ⟶ (markedContexts .bare).X

abbrev ModelComparison.X (t : ModelComparison R) (h : PhaseMode) :=
  (t.markedContexts h).X

variable (P : DiskComparisons l d) (t : ModelComparison R)

structure ModelLaws : Prop where
  segal (h : PhaseMode) : (t.X h).Segal
  diskCompatibility (h : PhaseMode) : DiskCompatibility (l h) (t.realize h)
  wordPlacement_obj (h : PhaseMode) (u : Word h) :
    (t.realize h).obj (wordPlacement u) = (P.diskModels h).words.obj u
  realizesPlacement (h : PhaseMode) (a : PlacedLabels h diskContext) :
    StrandPlacement.Placement (F := fun _ => disk) (G := disk) (diskEmbedding a)
      (fun i => (P.diskModels h).words.obj (a.s.w i))
      ((t.realize h).obj a)
  erase_label {x : SurfaceContexts} (a : PlacedLabels .lifted x) :
    (t.erase.app x).obj a = erasePlacement a
  erase : CommutesWithErasure d t.erase (t.realize .lifted) (t.realize .bare)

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

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

abbrev reflections := allowFlip diskReflections ⋙ includeContexts diskAtlas_decomposable true

lemma reflection_preservesCuts : PreservesCuts reflections :=
  (allowFlip_preservesCuts diskReflections).comp (up_preservesCuts diskAtlas_decomposable true)

abbrev ModelComparison.reflectedDiagram (t : ModelComparison R) :=
  reflection_preservesCuts.pullObj (t.X .lifted)

abbrev ModelComparison.diskRestriction (t : ModelComparison R) (h : PhaseMode) :=
  restrictToAtlas diskAtlas_decomposable (t.X h)

abbrev ModelComparison.diskCategory (t : ModelComparison R) (h : PhaseMode) :=
  ((t.X h).obj diskContext).bundled

abbrev core (P : DiskComparisons l d) : AnnularModel R P.constraints := ⟨models, P.diskModels⟩

abbrev diskPalette (h : PhaseMode) :=
  LabelledWord.wordRepresentations h (SlotSystem.slots (AtlasContexts diskAtlas))

structure MatrixComparison (P : DiskComparisons l d) (t : ModelComparison R) where
  labelRule (h : PhaseMode) : (diskPalette h).ScalarRealization (t.diskRestriction h)
  label_labelRule {h : PhaseMode} {x : AtlasContexts diskAtlas} (a : PlacedLabels h (diskInclusion.obj x)) :
    (labelRule h).label (x := x) a = label a
  bijectiveOnHoms (h : PhaseMode) (a b : PlacedLabels h diskContext) :
    (labelRule h).FullyFaithful (x := diskMarking.one) a b
  motionInvariant (h : PhaseMode) : DegreeBound (S := t.diskCategory h) id

  erased_key {x : AtlasContexts diskAtlas} (a : PlacedLabels .lifted (diskInclusion.obj x)) :
    LabelledWord.erase ((labelRule .lifted).label (x := x) a) =
      (labelRule .bare).label (x := x) ((t.erase.app (diskInclusion.obj x)).obj a)
  erased {a b : PlacedLabels .lifted diskContext} (u : (t.diskCategory .lifted).cohomology a b)
      (i : LabelledWord.cols ((labelRule .lifted).label (x := diskMarking.one) a))
      (j : LabelledWord.cols ((labelRule .lifted).label (x := diskMarking.one) b)) :
    (labelRule .bare).read (x := diskMarking.one)
        (s := (t.erase.app diskContext).obj a) (t := (t.erase.app diskContext).obj b)
        (mapH ((t.erase.app diskContext).map a b) u)
        ((diskPalette .bare).transportIndex (x := diskMarking.one) (erased_key (x := diskMarking.one) b) j)
        ((diskPalette .bare).transportIndex (x := diskMarking.one) (erased_key (x := diskMarking.one) a) i) =
      (labelRule .lifted).read (x := diskMarking.one) (s := a) (t := b) u j i

  frame : reflectedDisk.DiskDiagram (core P) t.reflectedDiagram
  realization_agrees : frame.K = t.realize .lifted
  frame_label (u) : frame.marks.atWord u = wordPlacement u
  same_key {x : AtlasContexts diskAtlas} (a : PlacedLabels .lifted (diskInclusion.obj x)) :
    (labelRule .lifted).label (x := x) a =
      frame.scalarRealization.label (x := (includeDirect diskReflections).obj x) a
  same {a b : PlacedLabels .lifted diskContext} (u : (t.diskCategory .lifted).cohomology a b) (i j) :
    frame.scalarRealization.read (x := reflectedDisk.one) (s := a) (t := b) u
        ((JetRealization.diskMatrixLabels (ReflectionContexts diskReflections)).transportIndex (x := reflectedDisk.one) (same_key (x := diskMarking.one) b) j)
        ((JetRealization.diskMatrixLabels (ReflectionContexts diskReflections)).transportIndex (x := reflectedDisk.one) (same_key (x := diskMarking.one) a) i) =
      (labelRule .lifted).read (x := diskMarking.one) (s := a) (t := b) u j i

  labelRule_word {h : PhaseMode} {a : PlacedLabels h diskContext} (_c : Direct a) {u : Word h} (_r : a.s.Full u) :
    LabelledWord.w ((labelRule h).label (x := diskMarking.one) a) = u
  realizesWord {h : PhaseMode} {a : PlacedLabels h diskContext} (_c : Direct a) {u : Word h} (r : a.s.Full u) :
    RealizesWord disk u (locus (P.readers h).points a r.toOrderedBlocks) ((t.realize h).obj a)
  agreesWithReader {h : PhaseMode} {a b : PlacedLabels h diskContext} (c : Direct a) (e : Direct b)
      {u v : Word h} (r : a.s.Full u) (s : b.s.Full v)
      (g : (t.diskCategory h).cohomology a b) (j i) :
    (P.readers h).matrix (realizesWord c r) (realizesWord e s) ((t.realize h).map (i := a) (j := b) g)
        (Word.castCol (labelRule_word e s) j)
        (Word.castCol (labelRule_word c r) i) =
      (labelRule h).read (x := diskMarking.one) (s := a) (t := b) g j i

namespace MatrixComparison
variable (A : MatrixComparison P t)

lemma label_root (s : DiskWords h) :
    (A.labelRule h).label (x := diskWordContext h s) (PlacedLabels.root s) =
      s.fiber s.direct (fun i => i) :=
  (A.label_labelRule (x := diskWordContext h s) _).trans (DiskComparison.label_root s)

end MatrixComparison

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

lemma cast_col {u v : Word h} (e : v = u)
    (s : u.n = v.n) (i : v.cols) :
    Word.castCol e i = i ∘ finCongr s := by
  cases e
  rfl

variable {R : PhasedCategories} {m : WireTransport R h} (L : RespectsMotion disk m)
variable {x y x' y' : PhasedTangle (nil h disk.cylinder)} {u v u' v' : Word h}
  {p : Fin u.n → disk.surface.X} {q : Fin v.n → disk.surface.X}
  {p' : Fin u'.n → disk.surface.X} {q' : Fin v'.n → disk.surface.X}

lemma applyReflection
    (A : RealizesWord disk u p x) (B : RealizesWord disk v q y) (g)
    (A' : RealizesWord disk u' p' x') (B' : RealizesWord disk v' q' y') (g')
    (w₁ : x = x') (w₂ : y = y')
    (e₁ : Fin u.n ≃ Fin u'.n) (e₂ : Fin v.n ≃ Fin v'.n)
    (d₁ : p' ∘ e₁ = p) (d₂ : q' ∘ e₂ = q)
    (tag : ArrowMonoid.tag (A := (disk.SurfaceCategory R h).underlying) (i := x) (j := y) g =
      ArrowMonoid.tag (A := (disk.SurfaceCategory R h).underlying) (i := x') (j := y') g')
    (i : v'.cols) (j : u'.cols) :
    L.matrix A' B' g' i j = L.matrix A B g (i ∘ e₂) (j ∘ e₁) := by

  cases w₁; cases w₂
  cases ArrowMonoid.tag_inj tag
  let S := disk.SurfaceCategory R h
  have a : (L.matrix A' B' g * L.matrix A A' (S.one x)) i (j ∘ e₁) =
      L.matrix A' B' g i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [L.permutation A A' e₁ d₁, ite_eq_left rfl, mul_one]
    · intro k _ n
      rw [L.permutation A A' e₁ d₁, ite_eq_right, mul_zero]
      intro e
      exact n (funext fun z => by obtain ⟨w, rfl⟩ := e₁.surjective z; exact congrFun e.symm w)
    · exact fun h => (h (Finset.mem_univ _)).elim
  have b : (L.matrix B B' (S.one y) * L.matrix A B g) i (j ∘ e₁) =
      L.matrix A B g (i ∘ e₂) (j ∘ e₁) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (i ∘ e₂)]
    · rw [L.permutation B B' e₂ d₂, ite_eq_left rfl, one_mul]
    · intro k _ n
      rw [L.permutation B B' e₂ d₂, ite_eq_right n, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [← a, ← b, ← L.toStrandRepresentation.zoom_mul, ← L.toStrandRepresentation.zoom_mul,
      Morita.id_cohomComp, Morita.cohomComp_id]

end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.SpatialAlgebra Skein.EnhancedSewing AnnularWords
attribute [local instance] DGCat.relativeDK
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 60000

variable {S : PhasePair} {R : S.Reflection}

namespace DiskComparison

def diskComparison (P : DiskModels R) : ModelComparison R.diskAction where
  markedContexts h := ⟨cylinderDiagram S h, assignCylinderLabels P h⟩
  realize h := MarkedDG.strict (realizationMap P h disk_decomposable)
  erase := eraseLabels P

lemma diskComparison_thaws (P : DiskModels R) :
    ∀ x Q (r : Q ⟶ AtlasContexts.prism x.underlying),
      WeakEq ((diskComparison P).reflectedDiagram.map (ReflectionContexts.includeDirectPart.map
            (AtlasContexts.reparametrize x r)).active) :=
  fun x _ r => (here_iff _).mp (y_here P .lifted diskAtlas_decomposable) r.op x.underlying.fiber

end DiskComparison

abbrev DiskModelDisplay (P : DiskModels R) :=
  DiskComparison.MatrixComparison P (DiskComparison.diskComparison P)

abbrev markedCylinderDiagram (P : DiskModels R) (h : PhaseMode) : MarkedDiagram (diskTuple h) :=
  MarkedDiagram.mk (diskGeneratedDiagram P h) PlacedLabels.root

end Holonomy

end

end OAI.Geometry.ExoticSphere

/-! `RealizesWord` and readings at the sphere. -/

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

lemma diskEmbedding_clean (a : PlacedLabels h diskContext) :
    StrandPlacement.Clean (diskEmbedding a) :=
  fun {i j} n =>
    (SurfaceContexts.disjointFamily a.f singleSlot).disjointImages n
      (SurfaceContexts.hits (mapsTo_uniqueSlot a i)) (SurfaceContexts.hits (mapsTo_uniqueSlot a j))
      Topology.Prism.unit.point

lemma direct_word {a : PlacedLabels h x} (c : Direct a)
    {u : Word h} (r : a.s.Full u) :
    (label a).w = u := by
  unfold label
  rw [c, nom_direct]
  exact (a.s.wordPattern a.s.direct).agree r

private def pullNamed (S T : Morita.BundledCategory) (w : S → Word h)
    (f : S.underlying.indexed ⟶ T.underlying.indexed) (ff : MarkedDG.QuasiFullyFaithful f)
    (r : Representation w (S := T) f.obj) : Representation w (S := S) id :=
  r.pull (T := S) id (fun i j => f.map (i := i) (j := j)) ff
    (fun i j k => f.map_mul (i := i) (j := j) (k := k)) f.map_one

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

include s

lemma realizes_layout (a : PlacedLabels h diskContext) {d : a.s.Tag} (c : signs a = d)
    {u : Word h} (r : a.s.WordPattern d u) :
    RealizesWord disk u (locus (P.readers h).points a r.toOrderedBlocks) ((t.realize h).obj a) := by
  refine RealizesWord.placeFamily (F := fun _ => disk) (G := disk)
    (fun i => (P.readers h).realizesWord (a.s.w i)) (diskEmbedding a)
    (diskEmbedding_clean a) (s.realizesPlacement h a)
    r.index r.covers (locus_pin _ _ _) ?_
  intro i j
  rw [r.signs, DiskWords.signed, diskEmbedding_flip, c]

lemma realizes_actual_word (a : PlacedLabels h diskContext) :
    RealizesWord disk (signedWords a).actual (points (P.readers h).points a)
      ((t.realize h).obj a) :=
  s.realizes_layout a rfl (a.s.wordPattern _)

def preservesVacuum (h : PhaseMode) :
    Representation (fun a : PlacedLabels h diskContext => (signedWords a).actual)
    (S := t.diskCategory h) id :=
  pullNamed (t.diskCategory h) (disk.SurfaceCategory R h) _ (t.realize h) (s.diskCompatibility h).ff
    ((P.readers h).toRepresentation.reindex (fun a => (s.realizes_actual_word a).framedWord))

end ModelLaws

def Correction.draw {p : RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism}
    (C : Correction p)
    {ι : Type} (x : ι → SignedDisks h)
    {S : Morita.BundledCategory} {cl : ι → S} (w : Representation (fun i => (x i).actual) cl) :
    Representation (fun i => (x i).nominalWord) cl where
  degreeBound := w.degreeBound
  map {i j} := (C.send (x i) (x j)).toLinearMap.comp w.map
  mul {i j k} v u := by
    change C.send _ _ (w.map _) = _
    rw [w.mul, C.mul (x i) (x j) (x k)]
    rfl
  one i := by
    change C.send _ _ (w.map _) = _
    rw [w.one, C.one]
  map_eq_zero_of_degree_ne {i j} u {d} e f := by
    change C.send _ _ (w.map _) = _
    rw [w.map_eq_zero_of_degree_ne u e f, map_zero]
  faithful {i j} u a b :=
    w.faithful u a ((C.send (x i) (x j)).injective (b.trans (map_zero _).symm))
  range i j f := by
    obtain ⟨g, rfl⟩ := (C.send (x i) (x j)).surjective f
    rw [C.iff_mem, w.range i j g]

    exact exists_congr fun _ =>
      and_congr Iff.rfl (C.send (x i) (x j)).injective.eq_iff.symm

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

def adjustedLabel (h : PhaseMode) :
    Representation (fun a : PlacedLabels h diskContext => (label a).w)
    (S := t.diskCategory h) id :=
  C.draw signedWords (s.preservesVacuum h)

/-- Reading in actual coordinates. -/
def matrix (a b : PlacedLabels h diskContext) (g : (t.diskCategory h).cohomology a b) :
    (signedWords a).arr (signedWords b) :=
  (s.preservesVacuum h).map (i := a) (j := b) g

def adjustedMatrix (a b : PlacedLabels h diskContext) (g : (t.diskCategory h).cohomology a b) :
    (signedWords a).arr (signedWords b) :=
  C.send (signedWords a) (signedWords b) (s.matrix a b g)

lemma raw_zoom (a b : PlacedLabels h diskContext) (g : (t.diskCategory h).cohomology a b) :
    s.matrix a b g =
      (P.readers h).matrix (s.realizes_actual_word a) (s.realizes_actual_word b)
        ((t.realize h).map (i := a) (j := b) g) := rfl

lemma adjustedLabel_map (a b : PlacedLabels h diskContext) (g : (t.diskCategory h).cohomology a b) :
    (s.adjustedLabel C h).map (i := a) (j := b) g = s.adjustedMatrix C a b g := rfl

lemma shown_direct (a b : PlacedLabels h diskContext) (ca : Direct a) (cb : Direct b)
    (g : (t.diskCategory h).cohomology a b) :
    s.adjustedMatrix C a b g = s.matrix a b g :=
  C.direct _ _ _ ca cb

lemma on_axis {a b : PlacedLabels h diskContext} (g : (t.diskCategory h).cohomology a b)
    {u v : Word h} {p : Fin u.n → disk.surface.X} {q : Fin v.n → disk.surface.X}
    {x y : PhasedTangle (nil h disk.cylinder)}
    (A : RealizesWord disk u p x) (B : RealizesWord disk v q y)
    (g' : (disk.SurfaceCategory R h).cohomology x y)
    (ex : x = (t.realize h).obj a) (ey : y = (t.realize h).obj b)
    (e : Fin u.n ≃ Fin a.s.width) (f : Fin v.n ≃ Fin b.s.width)
    (ep : points (P.readers h).points a ∘ e = p)
    (eq : points (P.readers h).points b ∘ f = q)

    (tag : (t.realize h).monoidMap (ArrowMonoid.tag g) = ArrowMonoid.tag g')
    (i : (signedWords b).cols) (j : (signedWords a).cols) :
    s.matrix a b g i j = (P.readers h).matrix A B g' (i ∘ f) (j ∘ e) := by
  rw [s.raw_zoom]
  exact DiskComparison.applyReflection (P.readers h).toRespectsMotion A B g'
    (s.realizes_actual_word a) (s.realizes_actual_word b) _
    ex ey e f ep eq tag.symm i j

lemma radius (a : PlacedLabels h diskContext) (v : WordSites h)
    {n : ℕ} (r : OrderedBlocks a.s.shape n) :
    points v a ∘ finCongr r.length = locus v a r := by
  obtain rfl : n = a.s.width := r.length
  rw [Subsingleton.elim r a.s.orderedBlocks]
  rfl

lemma eval_of_representative {a b : PlacedLabels h diskContext} (ca : Direct a) (cb : Direct b)
    (g : (t.diskCategory h).cohomology a b)
    {u v : Word h} (r : a.s.Full u) (w : b.s.Full v)
    {p : Fin u.n → disk.surface.X} {q : Fin v.n → disk.surface.X}
    {x y : PhasedTangle (nil h disk.cylinder)}
    (A : RealizesWord disk u p x) (B : RealizesWord disk v q y)
    (g' : (disk.SurfaceCategory R h).cohomology x y)
    (ex : (t.realize h).obj a = x) (ey : (t.realize h).obj b = y)
    (ep : locus (P.readers h).points a r.toOrderedBlocks = p)
    (eq : locus (P.readers h).points b w.toOrderedBlocks = q)
    (tag : (t.realize h).monoidMap (ArrowMonoid.tag g) = ArrowMonoid.tag g')
    (i : (signedWords b).cols) (j : (signedWords a).cols) :
    s.adjustedMatrix C a b g i j =
      (P.readers h).matrix A B g'
        (Word.castCol (direct_word cb w) i)
        (Word.castCol (direct_word ca r) j) := by

  rw [s.shown_direct C a b ca cb, cast_col (direct_word cb w) w.length,
    cast_col (direct_word ca r) r.length]
  exact s.on_axis g A B g' ex.symm ey.symm
    (finCongr r.length) (finCongr w.length)
    ((radius a _ r.toOrderedBlocks).trans ep) ((radius b _ w.toOrderedBlocks).trans eq) tag i j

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

lemma post_tag {A B : DGCat} {D : MarkedDG} (f : A ⟶ B)
    (K : B.marked ⟶ D) {a b : A.Obj} (g : A.bundled.cohomology a b) :
    K.monoidMap (ArrowMonoid.tag (mapH (f.map a b) g)) =
      (MarkedDG.strict f ≫ K).monoidMap (ArrowMonoid.tag g) := by
  rw [MarkedDG.comp_monoidMap, MarkedDG.Hom.monoidMap_tag (MarkedDG.strict f), MarkedDG.strict_map]

lemma side_tag {A : MarkedDG} {I J : Type} {B : Morita.IndexedCategory I}
    {D : Morita.IndexedCategory J}
    (K : A ⟶ B.indexed) {f : I → J} (F : Morita.QuasiFunctor B D f)
    {a b : A.Obj} (g : A.dg.cohomHom a b) :
    (K ≫ F.markedMap).monoidMap (ArrowMonoid.tag g) = ArrowMonoid.tag
      (F.mapCohomology (K.map g)) := by
  rw [MarkedDG.comp_monoidMap, MarkedDG.Hom.monoidMap_tag, MarkedDG.Hom.monoidMap_tag,
      MarkedDG.marked_map]

lemma turn_send {p : RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism}
    (C : Correction p)
    (s t : DiskWords h) {d d' : s.Tag} {e e' : t.Tag}
    (de : d = d') (ee : e = e')
    (u : (SignedDisks.mk s d).arr ⟨t, e⟩) :
    C.send ⟨s, d⟩ ⟨t, e⟩ u = C.send ⟨s, d'⟩ ⟨t, e'⟩ u := by
  cases de; cases ee; rfl

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

abbrev ModelComparison.surfaceCategory (t : ModelComparison R) (h : PhaseMode)
    (x : SurfaceContexts) :=
  ((t.X h).obj x).bundled

abbrev mapClass (t : ModelComparison R) {f : x ⟶ diskContext} (hf : Active f)
    (a b : PlacedLabels h x) (g : (t.surfaceCategory h x).cohomology a b) :
    (t.diskCategory h).cohomology (a.push hf) (b.push hf) :=
  mapH (((t.X h).map hf).map a b) g

namespace ModelLaws
variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

def mapMatrix {f : x ⟶ diskContext} (hf : Active f) (a b : PlacedLabels h x)
    (g : (t.surfaceCategory h x).cohomology a b) : (signedWords a).arr (signedWords b) :=
  s.adjustedMatrix C (a.push hf) (b.push hf) (mapClass t hf a b g)

lemma mapMatrix_of_noReflections {f : x ⟶ diskContext} (hf : Active f) (hf' : NoReflections f)
    (a b : PlacedLabels h x) (g : (t.surfaceCategory h x).cohomology a b) :
    s.mapMatrix C hf a b g =
      C.send (signedWords a) (signedWords b) (s.matrix (a.push hf) (b.push hf)
          (mapClass t hf a b g)) :=
  turn_send C a.s b.s (push_noReflections a hf hf') (push_noReflections b hf hf') _

end ModelLaws
end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere

/-! ## Binary disk test -/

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

attribute [local irreducible] OAI.CategoryTheory.BigradedDG.tensor Cochain.coh

lemma split_tag {X Y : DGCat} {I : Type} {A : Morita.IndexedCategory I}
    (f : X ⟶ Y ⊗ Y) (K : Y.marked ⟶ A.indexed)
    {p : I × I → I} (F : Morita.QuasiFunctor (A ⊠ A) A p)
    (d : X ⟶ Y) (sq : MarkedDG.strict f ≫ (K ⊗ₘ K) ≫ F.markedMap = MarkedDG.strict d ≫ K)
    {a b : X.Obj} (g : X.bundled.cohomology a b)
    (u : Y.bundled.cohomology (f.obj a).1 (f.obj b).1)
    (v : Y.bundled.cohomology (f.obj a).2 (f.obj b).2)
    (e : mapH (f.map a b) g = Morita.crossProduct u v) :
    K.monoidMap (ArrowMonoid.tag (mapH (d.map a b) g)) =
      ArrowMonoid.tag (F.mapCohomology₂ (K.map u) (K.map v)) := by
  rw [post_tag, ← sq]
  rw [← post_tag, e]
  rw [MarkedDG.comp_monoidMap, MarkedDG.Hom.monoidMap_tag, MarkedDG.Hom.monoidMap_tag]
  erw [MarkedDG.tensor_map K K u v, MarkedDG.marked_map]
  rfl

abbrev west (a : PlacedLabels h pairContext) := PlacedLabels.image diskOperations.p a

abbrev east (a : PlacedLabels h pairContext) := PlacedLabels.image diskOperations.q a

def splitPlacement (a : PlacedLabels h pairContext) :
    SignedDisks.Partition (signedWords a) (signedWords (west a)) (signedWords (east a)) :=
  (imageTrace _ a).partition (imageTrace _ a) diskOperations.cut

def splitIndex (a : PlacedLabels h pairContext) :
    Fin ((west a).s.width + (east a).s.width) ≃ Fin a.s.width :=
  (splitPlacement a).fork.index (west a).s.orderedBlocks (east a).s.orderedBlocks a.s.orderedBlocks

lemma reindex_append (a : PlacedLabels h pairContext) (i : (signedWords a).cols) :
    i ∘ splitIndex a = Fin.append ((splitPlacement a).left i) ((splitPlacement a).right i) := by
  funext z
  induction z using Fin.addCases
  · erw [Fin.append_left, Function.comp_apply, splitIndex, DiskWords.Partition.index_left]
    rfl
  · erw [Fin.append_right, Function.comp_apply, splitIndex, DiskWords.Partition.index_right]
    rfl

lemma points_stack (a : PlacedLabels h pairContext) (v : WordSites h) :
    points v (stack a) ∘ splitIndex a = Fin.append
      (diskPair.l.base ∘ points v (west a))
      (diskPair.r.base ∘ points v (east a)) :=
  locus_stack (imageTrace _ a) (imageTrace _ a)
    (west a).s.orderedBlocks (east a).s.orderedBlocks a.s.orderedBlocks v

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

include s

lemma splitPlacement_wire (a : PlacedLabels h pairContext) :
    (diskPair.two R h).obj ((t.realize h).obj (west a)) ((t.realize h).obj (east a)) =
      (t.realize h).obj (stack a) :=
  congrFun (congrArg MarkedDG.Hom.obj (s.diskCompatibility h).pair) a

variable (a b : PlacedLabels h pairContext)
  (g : (t.surfaceCategory h pairContext).cohomology a b)
  (u : (t.diskCategory h).cohomology (west a) (west b))
  (v : (t.diskCategory h).cohomology (east a) (east b))
  (e : mapH (((t.X h).split diskOperations.cut).map a b) g = Morita.crossProduct u v)

include e

lemma mapClass_pair :
    (t.realize h).monoidMap (ArrowMonoid.tag (mapClass t diskOperations.stack a b g)) =
      ArrowMonoid.tag ((R.binaryOp (diskPair.two R h)).mapCohomology₂
        ((t.realize h).map (i := west a) (j := west b) u)
        ((t.realize h).map (i := east a) (j := east b) v)) := by
  exact split_tag (A := disk.SurfaceCategory R h |>.underlying) ((t.X h).split diskOperations.cut)
    (t.realize h)
    (R.binaryOp (diskPair.two R h))
    ((t.X h).map diskOperations.stack) (s.diskCompatibility h).pair
    (a := a) (b := b) g u v e

lemma raw_pair :
    (splitPlacement a).Paired (splitPlacement b)
      (s.matrix (stack a) (stack b) (mapClass t diskOperations.stack a b g))
      (s.matrix (west a) (west b) u)
      (s.matrix (east a) (east b) v) := by
  intro i j
  have pa := (s.realizes_actual_word (west a)).join (s.realizes_actual_word (east a)) diskPair R
  have pb := (s.realizes_actual_word (west b)).join (s.realizes_actual_word (east b)) diskPair R
  refine (s.on_axis (mapClass t diskOperations.stack a b g)
    pa pb _ (s.splitPlacement_wire a) (s.splitPlacement_wire b)
    (splitIndex a) (splitIndex b) (points_stack a _) (points_stack b _) (s.mapClass_pair a b g u v e) i j).trans ?_
  erw [reindex_append b, reindex_append a]

  rw [s.raw_zoom, s.raw_zoom]
  exact (P.readers h).tensorCompatible.binary diskPair
    (s.realizes_actual_word (west a)).framedWord (s.realizes_actual_word (west b)).framedWord
    (s.realizes_actual_word (east a)).framedWord (s.realizes_actual_word (east b)).framedWord
    ((t.realize h).map (i := west a) (j := west b) u)
    ((t.realize h).map (i := east a) (j := east b) v)
    pa pb _ _ _ _

lemma pairing_on_stack :
    (splitPlacement a).Paired (splitPlacement b)
      (s.mapMatrix C diskOperations.stack a b g)
      (s.adjustedMatrix C (west a) (west b) u)
      (s.adjustedMatrix C (east a) (east b) v) := by
  rw [s.mapMatrix_of_noReflections C diskOperations.stack stack_noReflections]
  exact C.paired (s.raw_pair a b g u v e)

end ModelLaws
end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere
