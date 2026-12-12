import OAI.Geometry.ExoticSphere.Holonomy.MarkedLifts
import OAI.Geometry.ExoticSphere.JetRealization.DiskDiagram

/-!
A frame identifies the marked disk diagram on words and compares its distinguished endomorphisms.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded Holonomy
open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing

abbrev markedInclusion (X : MarkedDiagram phasedWordLabel) :
    (markedWords X).indexed ⟶ (X.base.obj diskMarking.one).marked :=
  wordEvaluation.inclusion (wordLabel diskMarking.one) X

lemma markedInclusion_ff (X : MarkedDiagram phasedWordLabel) :
    MarkedDG.QuasiFullyFaithful (markedInclusion X) :=
  (wordEvaluation.markedObject (wordLabel diskMarking.one) X).qff

lemma markedInclusion_vacuum (X : MarkedDiagram phasedWordLabel) :
    (markedInclusion X).obj Word.nil = diskMarking.blankObj X.base := by
  change MarkedDiagram.labelAt phasedWordLabel (MarkedDiagram.vacant phasedWordLabel
      diskMarking.one) X = _
  rw [MarkedDiagram.vacant_eq_transport phasedWordLabel diskMarking.active_unit,
      MarkedDiagram.vacant_emptyMark phasedWordLabel diskMarking.empty_slots]
  rfl

abbrev unreflectedY (Y : SplitDiagram (ReflectionContexts diskReflections) DGCat) :=
  (includeDirect_preservesCuts diskReflections).pullObj Y

variable {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}

abbrev markWords (f : JetRealization.PhasedWord → (Y.obj reflectedDisk.one).Obj) :
    MarkedDiagram phasedWordLabel :=
  .mk (unreflectedY Y) (fun i => f i.1)

lemma markWords_obj {f : JetRealization.PhasedWord → (Y.obj reflectedDisk.one).Obj}
    (e : f Word.nil = reflectedDisk.blankObj Y)
    (w : JetRealization.PhasedWord) : (markedInclusion (markWords f)).obj w = f w := by
  by_cases q : w.n = 0
  · rw [diskLabel_n q, markedInclusion_vacuum]
    exact e.symm
  · change MarkedDiagram.labelAt phasedWordLabel (wordLabel diskMarking.one w) (markWords f) = _
    rw [diskMark_nonempty _ w q]
    rfl

variable {R : PhasedCategories} {b : CylinderOps}

abbrev includeWords (D : AnnularModel R b) :
    (JetBounds.DiskWords D).indexed ⟶ (JetRealization.DiskOperations.annularCategory
        D).underlying.indexed :=
  ((JetRealization.DiskOperations.annularCategory D).underlying.inclusion
      (D.model .lifted).words.obj).markedMap

lemma sub_named_ff {I J : Type} (A : Morita.IndexedCategory J) (f : I → J) :
    MarkedDG.QuasiFullyFaithful (A.inclusion f).markedMap := by
  intro i j
  rw [funext (MarkedDG.marked_map _), funext (A.inclusion_apply f)]
  exact Function.bijective_id

lemma includeWords_ff (D : AnnularModel R b) : MarkedDG.QuasiFullyFaithful (includeWords D) :=
  sub_named_ff _ _

variable {D : AnnularModel R b}
variable (F : reflectedDisk.DiskDiagram D Y)

abbrev markedDiagramOfFrame : MarkedDiagram phasedWordLabel := markWords F.marks.atWord

def compareWords :
    (markedWords (markedDiagramOfFrame F)).indexed ⟶ (JetBounds.DiskWords D).indexed :=
  (includeWords_ff D).lift (markedInclusion (markedDiagramOfFrame F) ≫ F.K) id fun i =>
    (congrArg F.K.obj (markWords_obj F.marks.at_empty i)).trans (F.obj i)

lemma compareWords_componentComparison :
    compareWords F ≫ includeWords D = markedInclusion (markedDiagramOfFrame F) ≫ F.K :=
  (includeWords_ff D).lift_comp ..

lemma compareWords_obj : (compareWords F).obj = id := rfl

lemma compareWords_ff : MarkedDG.QuasiFullyFaithful (compareWords F) := by
  apply (includeWords_ff D).of_comp
  rw [compareWords_componentComparison]
  exact (markedInclusion_ff _).comp F.ff

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere
