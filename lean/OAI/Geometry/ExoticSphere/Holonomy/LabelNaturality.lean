import OAI.Geometry.ExoticSphere.Holonomy.MatrixEvaluation

/-!
A map of placement contexts with a compatible slot map induces a natural labeling by placed words.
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

open Disk.MatrixEntries
set_option maxHeartbeats 30000

universe u v

abbrev slotPalette (h : PhaseMode) (J : Type u) [Category.{v} J] [HasProjections J] :=
  LabelledWord.wordRepresentations h (SlotSystem.slots J)

variable {J : Type u} [Category.{v} J] [HasProjections J]

section Adapt
variable {o : J}

lemma mem_iff_intertwines (slot : Unique (Slot o)) (a b : LabelledWord h (Slot o))
    (m : RepHom a.w b.w) :
    m ∈ (slotPalette h J).scalarHom (x := o) a b ↔ Intertwines a.w b.w m := by
  refine (MatrixModule.mem_scalar ..).trans ?_
  change (∀ g : Slot o → GL₂, m * a.gaugeMatrix g = b.gaugeMatrix g * m) ↔ _
  constructor
  · intro e g
    rw [← LabelledWord.gaugeMatrix_constant, ← LabelledWord.gaugeMatrix_constant]
    exact e _
  · intro e g
    have t : g = fun _ => g slot.default := funext (fun i => congrArg g (slot.uniq i))
    rw [t, LabelledWord.gaugeMatrix_constant, LabelledWord.gaugeMatrix_constant]
    exact e _

variable {X : SplitDiagram J DGCat}

abbrev LabelGrading (K : Indices (slotPalette h J) X) (o : J) :=
  Representation (fun a : (X.obj o).Obj => LabelledWord.w (K.key a))
    (S := (X.obj o).bundled) id

private lemma matrix_one_congr_decidableEq (ι : Type) (d e : DecidableEq ι) :
    (letI := d; (1 : Matrix ι ι ℂ)) = (letI := e; (1 : Matrix ι ι ℂ)) := by
  rw [Subsingleton.elim d e]

variable {K : Indices (slotPalette h J) X}

def realizeAtSlot (slot : Unique (Slot o)) (w : LabelGrading K o) : MatrixEvaluation K o where
  evaluate {a b} := w.map (i := a) (j := b)
  mem_block {a b} u :=
    (mem_iff_intertwines slot _ _ _).mpr (w.intertwines (i := a) (j := b) u)
  zero_of_degree_ne {a b} {u} := w.map_eq_zero_of_degree_ne (i := a) (j := b) u
  unit a := (w.one a).trans (matrix_one_congr_decidableEq _ _ _)
  mul {a b c} := w.mul (i := a) (j := b) (k := c)

lemma bijectiveOnHoms_of_comparison {slot : Unique (Slot o)} {w : LabelGrading K o}
    (s : Disk.MatrixEntries.Generators (realizeAtSlot slot w)) (a b : (X.obj o).Obj) :
    s.matrixRepresentation.FullyFaithful a b := by
  constructor
  · intro u g e
    exact w.faithful (i := a) (j := b) u g ((s.agrees u).symm.trans e)
  · intro m hm
    obtain ⟨u, g, e⟩ := (w.range a b m).mp ((mem_iff_intertwines slot (K.key a) (K.key b) m).mp hm)
    exact ⟨u, g, (s.agrees u).trans e⟩

lemma cast_cast_symm {a b : (slotPalette h J).Label o} (e : a = b) (i) :
    (slotPalette h J).transportIndex e ((slotPalette h J).transportIndex e.symm i) = i := by
  cases e; rfl

lemma piece_pull {o' : J} {f : o ⟶ o'}
    {a : LabelledWord h (Slot o)} {b : LabelledWord h (Slot o')}
    (p : a.Subword (slotMap f) b) (i : a.cols) :
    (slotPalette h J).transportIndex (p.tag_eq (p := f) _) ((slotPalette h J).col f i) =
      p.col i := by
  rw [p.col_eq (p := f), cast_cast_symm]

end Adapt

structure LabelFunctor (h : PhaseMode) (F : J ⥤ SurfaceContexts) where
  preservesCuts : PreservesCuts F
  noReflections_or_phased {a b : J} (f : a ⟶ b) : NoReflections (F.map f) ∨ h = .lifted
  slotMap (a : J) : Slot (F.obj a) → Slot a
  labelFunctor {a b : J} (f : a ⟶ b) (i : Slot (F.obj a)) :
    HasSlots.slotMap f (slotMap a i) = (HasSlots.slotMap (F.map f) i).map (slotMap b)

namespace LabelFunctor
variable {F : J ⥤ SurfaceContexts} (L : LabelFunctor h F)
  {o k l : J}
  {R : PhasedCategories}

def code (a : PlacedLabels h (F.obj o)) : LabelledWord h (Slot o) :=
  (label a).push (L.slotMap o)

def piece {f : o ⟶ k} {a : PlacedLabels h (F.obj o)} {b : PlacedLabels h (F.obj k)}
    (p : Subconfiguration (F.map f) a b) :
    (L.code a).Subword (HasSlots.slotMap f) (L.code b) :=
  (p.piece (L.noReflections_or_phased f)).push _ _ _ (L.labelFunctor f)

abbrev pullback (t : ModelComparison R) :=
  L.preservesCuts.pullObj (t.X h)

def comparisonKeys (t : ModelComparison R) : Indices (slotPalette h J) (L.pullback t) where
  key := L.code
  map_key hf a := (L.piece (carry (L.preservesCuts.active hf) a)).tag_eq _
  left_key _ a := (L.piece (imageTrace _ a)).tag_eq _
  right_key _ a := (L.piece (imageTrace _ a)).tag_eq _

lemma map_active_column (t : ModelComparison R) {f : o ⟶ k} (hf : Active f)
    (a : PlacedLabels h (F.obj o)) (i : (signedWords a).cols) :
    (L.comparisonKeys t).col hf (s := a) i = i :=
  (piece_pull (L.piece (carry (L.preservesCuts.active hf) a)) i).trans
    (carry_idx (L.preservesCuts.active hf) (L.noReflections_or_phased f) a i)

abbrev pushLabel (f : o ⟶ k) (a : PlacedLabels h (F.obj o)) :=
  PlacedLabels.image (F.map f) a

def partition {p : o ⟶ k} {q : o ⟶ l} (c : Cuts p q) (a : PlacedLabels h (F.obj o)) :
    SignedDisks.Partition (signedWords a) (signedWords (pushLabel p a))
      (signedWords (pushLabel q a)) :=
  (imageTrace _ a).partition (imageTrace _ a) (L.preservesCuts.cuts c)

lemma left (t : ModelComparison R) {p : o ⟶ k} {q : o ⟶ l} (c : Cuts p q)
    (a : PlacedLabels h (F.obj o)) (i : (signedWords a).cols) :
    (L.comparisonKeys t).left c (s := a) i = (L.partition c a).left i :=
  piece_pull (L.piece (imageTrace (F.map p) a)) i

lemma right (t : ModelComparison R) {p : o ⟶ k} {q : o ⟶ l} (c : Cuts p q)
    (a : PlacedLabels h (F.obj o)) (i : (signedWords a).cols) :
    (L.comparisonKeys t).right c (s := a) i = (L.partition c a).right i :=
  piece_pull (L.piece (imageTrace (F.map q) a)) i

abbrev Evaluation (t : ModelComparison R) (h : PhaseMode) (x : SurfaceContexts) :=
  Representation (fun a : PlacedLabels h x => (label a).w) (S := t.surfaceCategory h x) id

def eval {t : ModelComparison R} (w : LabelFunctor.Evaluation t h y)
    (a b : PlacedLabels h y) (g : (t.surfaceCategory h y).cohomology a b) :
    (signedWords a).arr (signedWords b) :=
  w.map (i := a) (j := b) g

def test {t : ModelComparison R} (w : LabelFunctor.Evaluation t h y)
    {f : x ⟶ y} (hf : Active f)
    (a b : PlacedLabels h x) (g : (t.surfaceCategory h x).cohomology a b) :
    (signedWords a).arr (signedWords b) :=
  eval w (a.push hf) (b.push hf) (mapH (((t.X h).map hf).map a b) g)

variable {t : ModelComparison R}
  (slot : Unique (Slot k)) (w : LabelFunctor.Evaluation t h (F.obj k))

def realization : MatrixEvaluation (L.comparisonKeys t) k :=
  realizeAtSlot slot w

lemma transport_eq_test {f : o ⟶ k} (hf : Active f) (a b : PlacedLabels h (F.obj o))
    (g : (t.surfaceCategory h (F.obj o)).cohomology a b) :
    (L.realization slot w).along hf (s := a) (t := b) g =
      test w (L.preservesCuts.active hf) a b g := by
  apply Matrix.ext
  intro i j
  rw [MatrixEvaluation.along_entry, L.map_active_column, L.map_active_column]
  rfl

lemma compatible_of_test_eq {f f' : o ⟶ k} (hf : Active f) (hf' : Active f')
    (e : ∀ (a b : PlacedLabels h (F.obj o)) (g : (t.surfaceCategory h (F.obj o)).cohomology a b),
      test w (L.preservesCuts.active hf) a b g =
      test w (L.preservesCuts.active hf') a b g) :
    (L.realization slot w).IndependentOfMap hf hf' := by
  intro a b g
  rw [L.transport_eq_test, L.transport_eq_test, e]

lemma fixed {f : k ⟶ k} (hf : Active f)
    (e : ∀ (a b : PlacedLabels h (F.obj k)) (g : (t.surfaceCategory h (F.obj k)).cohomology a b),
      test w (L.preservesCuts.active hf) a b g = eval w a b g) :
    (L.realization slot w).Fixes hf := by
  intro a b g
  rw [L.transport_eq_test, e]
  rfl

open PlacedLabels in
def TensorCompatible {p q m : x ⟶ y} (w : LabelFunctor.Evaluation t h y) (c : Cuts p q)
    (hm : Active m) :
    Prop :=
  ∀ (a b : PlacedLabels h x)
    (g : (t.surfaceCategory h x).cohomology a b)
    (u : (t.surfaceCategory h y).cohomology (image p a) (image p b))
    (v : (t.surfaceCategory h y).cohomology (image q a) (image q b)),
    mapH (((t.X h).split c).map a b) g = Morita.crossProduct u v →
    ((imageTrace p a).partition (imageTrace q a) c).Paired ((imageTrace p b).partition
        (imageTrace q b) c)
      (test w hm a b g)
      (eval w (image p a) (image p b) u) (eval w (image q a) (image q b) v)

lemma preserves_pairing {p q m : o ⟶ k} (c : Cuts p q) (hm : Active m)
    (sq : TensorCompatible w (L.preservesCuts.cuts c) (L.preservesCuts.active hm)) :
    (L.realization slot w).PreservesProduct c hm := by
  intro a b g u v e i j
  rw [L.transport_eq_test, L.left, L.left, L.right, L.right]
  exact sq a b g u v e j i

lemma bijectiveOnHoms (foc : Disk.MatrixEntries.Generators (L.realization slot w))
    (a b : PlacedLabels h (F.obj k)) :
    foc.matrixRepresentation.FullyFaithful (x := k) a b :=
  bijectiveOnHoms_of_comparison (K := L.comparisonKeys t) (slot := slot) (w := w) foc a b

lemma read_eq_eval (foc : Disk.MatrixEntries.Generators (L.realization slot w))
    (a b : PlacedLabels h (F.obj k)) (g : (t.surfaceCategory h (F.obj k)).cohomology a b) :
    foc.matrixRepresentation.read (x := k) (s := a) (t := b) g = eval w a b g :=
  foc.agrees g

end LabelFunctor

namespace ModelLaws

variable {R : PhasedCategories} {l : ∀ h, WireTransport R h} {d : PhaseErasure R}
  {P : DiskComparisons l d} {t : ModelComparison R}

variable (s : ModelLaws P t) (C : Correction P.reversal.reflection)

lemma eval_adjustedLabel (a b : PlacedLabels h diskContext) (g : (t.diskCategory h).cohomology a b) :
    LabelFunctor.eval (s.adjustedLabel C h) a b g = s.adjustedMatrix C a b g :=
  s.adjustedLabel_map C a b g

lemma test {f : x ⟶ diskContext} (hf : Active f)
    (a b : PlacedLabels h x) (g : (t.surfaceCategory h x).cohomology a b) :
    LabelFunctor.test (s.adjustedLabel C h) hf a b g = s.mapMatrix C hf a b g :=
  s.eval_adjustedLabel C (a.push hf) (b.push hf) (mapClass t hf a b g)

end ModelLaws
end Holonomy.DiskComparison

end

end OAI.Geometry.ExoticSphere
