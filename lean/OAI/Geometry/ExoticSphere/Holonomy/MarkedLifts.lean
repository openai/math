import OAI.Geometry.ExoticSphere.Holonomy.RestrictionIsomorphisms
import OAI.Geometry.ExoticSphere.Holonomy.Stacking
import OAI.Geometry.ExoticSphere.JetRealization.DiskOperations

/-!
Lift a comparison of marked disk words through a fully faithful map on the chosen objects.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.Cylinder
open Skein.EnhancedSewing AnnularWords OAI.RepresentationTheory.Graded

set_option backward.isDefEq.respectTransparency false

namespace AtlasContexts

variable {A : Atlas}

variable (l : Fin 2 → A.Label)

abbrev pairContext : AtlasContexts A :=
  list Topology.Prism.unit l

abbrev pairProjection (i : Fin 2) : pairContext l ⟶ singleContext A (l i) :=
  restrictSlots (pairContext l) (fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim ..)

lemma tie : Cuts (pairProjection l 0) (pairProjection l 1) where
  fst := projects_pick (pairContext l) _ (fun i j h => (h.ne (Subsingleton.elim ..)).elim)
  snd := projects_pick (pairContext l) _ (fun i j h => (h.ne (Subsingleton.elim ..)).elim)
  compl := by
    rw [pairProjection, pairProjection, live_pick, live_pick]
    ext i
    change (∃ _ : Fin 1, (1 : Fin 2) = i) ↔ ¬ ∃ _ : Fin 1, (0 : Fin 2) = i
    change Fin 2 at i
    fin_cases i <;> decide

variable (k : A.Label)
  (p : SplitDirectEmbedding (A.productChart (l 0)) (A.productChart (l 1)) (A.productChart k))

def spanLine : (i : Fin 2) → DirectEmbedding (A.productChart (l i)) (A.productChart k)
| 0 => p.l
| 1 => p.r

lemma line_apart :
    Pairwise fun i j => (EmbeddingFamily.fix Topology.Prism.unit (spanLine l k p i)).DisjointImages
      (EmbeddingFamily.fix Topology.Prism.unit (spanLine l k p j)) := by
  intro i j h _
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact p.disjointImages
  · exact p.disjointImages.symm
  · exact (h rfl).elim

abbrev binaryPlacement : pairContext l ⟶ singleContext A k :=
  merge _ _ (.full _ (line_apart l k p) (fun i _ => (spanLine l k p i).direct))

lemma binaryPlacement_active : Active (binaryPlacement l k p) :=
  (active_iff _).mpr fun _ => ⟨(0 : Fin 1), trivial⟩

end AtlasContexts

def diskMarking : JetRealization.DiskOperations (AtlasContexts diskAtlas) where
  one := AtlasContexts.singleContext diskAtlas ()
  slot := inferInstanceAs (Unique (Fin 1))
  zero := AtlasContexts.emptyPoint diskAtlas
  empty_slots := AtlasContexts.emptyPoint_empty
  two := .pairContext fun _ => ()
  p := AtlasContexts.pairProjection (A := diskAtlas) (fun _ => ()) 0
  q := AtlasContexts.pairProjection (A := diskAtlas) (fun _ => ()) 1
  cut := AtlasContexts.tie (A := diskAtlas) _
  m := AtlasContexts.binaryPlacement (A := diskAtlas) (fun _ => ()) () diskPair
  stack := AtlasContexts.binaryPlacement_active _ _ _
  η := AtlasContexts.fromEmpty _
  active_unit := AtlasContexts.active_fromEmpty _

def reflectedDisk : JetRealization.DiskOperations (ReflectionContexts diskReflections) :=
  diskMarking.move (includeDirect_preservesCuts diskReflections) diskMarking.slot

abbrev nonemptyWord (h : PhaseMode) := { w : Word h // w.n ≠ 0 }

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J] {h : PhaseMode}

attribute [local instance] DGCat.relativeDK

abbrev constantLabel (x : J) (h : PhaseMode) : nonemptyWord h → J := fun _ => x

abbrev diskMark (h : PhaseMode) := constantLabel diskMarking.one h

abbrev phasedWordLabel := diskMark .lifted

lemma diskLabel_n {w : Word h} (e : w.n = 0) : w = Word.nil := by
  rcases w with ⟨⟨_, b⟩, _⟩
  cases e
  cases show b = Fin.elim0 by ext i; exact Fin.elim0 i
  rfl

variable [HasInitialNullary J]

def wordLabel (x : J) (w : Word h) : MarkedDiagram.Spot (constantLabel x h) x :=
  if e : w.n = 0 then MarkedDiagram.vacant _ _ else MarkedDiagram.projectLabel _ ⟨w, e⟩

lemma diskMark_diskLabel (x : J) (h : PhaseMode) :
    wordLabel x (Word.nil (h := h)) = MarkedDiagram.vacant _ _ :=
  rfl

lemma diskMark_nonempty (x : J) (w : Word h) (e : w.n ≠ 0) :
    wordLabel x w = MarkedDiagram.projectLabel _ ⟨w, e⟩ :=
  dite_eq_right e

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

open AnnularWords Skein.EnhancedSewing

/-- View at the marked disk. -/
abbrev wordEvaluation := MarkedDiagram.watch phasedWordLabel diskMarking.one

abbrev markedWords (X : MarkedDiagram phasedWordLabel) :
    CategoryTheory.BigradedDG.Morita.IndexedCategory (Word .lifted) :=
  wordEvaluation.fullSubcategory (wordLabel diskMarking.one) X

abbrev mapMarkedWords {X Y : MarkedDiagram phasedWordLabel} (d : DerivedHom X Y) :
    (markedWords X).indexed ⟶ (markedWords Y).indexed :=
  wordEvaluation.mapMarked (wordLabel diskMarking.one) d

/-- Unmarked arrow. -/
abbrev forgetLabels {I J : Type} [SmallCategory J] [HasProjections J] {r : I → J}
    {X Y : MarkedDiagram r} (d : DerivedHom X Y) : DerivedHom X.base Y.base :=
  (MarkedDiagram.derives_forget r).map d

def LiftsComparison {X Y : MarkedDiagram phasedWordLabel}
    {P Q : CategoryTheory.BigradedDG.Morita.IndexedCategory (Word .lifted)}
    (d : DerivedHom X Y) (badge : (markedWords Y).indexed ⟶ Q.indexed)
    (goal : P.indexed ⟶ Q.indexed) : Prop :=
  ∃ f : P.indexed ⟶ (markedWords X).indexed, f.obj = id ∧
    f ≫ mapMarkedWords d ≫ badge = goal

lemma forgetLabels_comp {I J : Type} [SmallCategory J] [HasProjections J] {r : I → J}
    {X Y Z : MarkedDiagram r} (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    forgetLabels (f ≫ g) = forgetLabels f ≫ forgetLabels g :=
  Homotopical.map_comp ..

lemma mapMarkedWords_comp {X Y Z : MarkedDiagram phasedWordLabel} (d : DerivedHom X Y)
    (e : DerivedHom Y Z) :
    mapMarkedWords (d ≫ e) = mapMarkedWords d ≫ mapMarkedWords e :=
  Evaluation.mapMarked_comp ..

section

variable {I J : Type} [SmallCategory J] [HasProjections J]
    (r : I → J) {U V W : SplitDiagram J DGCat}

/-- Basic liftability of markings along a known iso. -/
def LiftsMarkedIso (f : DerivedHom U V) : Prop :=
  ∀ t, ∃ s, ∃ g : DerivedHom (MarkedDiagram.mk (r := r) U s) (MarkedDiagram.mk V t), IsIso g ∧
    forgetLabels g = f

lemma LiftsMarkedIso.comp {r : I → J} {f : DerivedHom U V} {g : DerivedHom V W}
    (hf : LiftsMarkedIso r f) (hg : LiftsMarkedIso r g) :
    LiftsMarkedIso r (f ≫ g) := by
  intro u
  obtain ⟨t, k, _, rfl⟩ := hg u
  obtain ⟨s, h, _, rfl⟩ := hf t
  exact ⟨s, h ≫ k, inferInstance, Homotopical.map_comp ..⟩

lemma LiftsMarkedIso.of_we {f : U ⟶ V} (hf : WeakEq f) : LiftsMarkedIso r (ho f) := by
  intro t
  obtain ⟨s, k, hk⟩ := (objectFamilies_calm r hf).essentiallySurjective t
  let g : MarkedDiagram.mk (r := r) U s ⟶ MarkedDiagram.mk V t := ⟨f, k, hk⟩
  exact ⟨s, ho g, WeakEq.isIso hf, Homotopical.map_ho ..⟩

lemma LiftsMarkedIso.of_inv_we {f : U ⟶ V} (hf : WeakEq f) :
    letI := hf.isIso
    LiftsMarkedIso r (inv (ho f)) := by
  intro s
  let t := (objectFamilies r).mapLabel f s
  let g : MarkedDiagram.mk (r := r) U s ⟶ MarkedDiagram.mk V t := LabelTransport.strict f rfl
  have := hf.isIso
  have : IsIso (ho g) := WeakEq.isIso hf
  exact ⟨t, inv (ho g), inferInstance, by
    refine IsIso.eq_inv_of_hom_inv_id ?_
    have e : forgetLabels (ho g) = ho f := Homotopical.map_ho ..
    rw [← e]
    unfold forgetLabels
    rw [← Homotopical.map_comp, IsIso.hom_inv_id, Homotopical.map_id]
    rfl⟩

end

variable {A : Atlas} {k : A.Key}
    {X₀ Y₀ : MarkedDiagram phasedWordLabel}
    {X : SplitDiagram (AtlasContexts A.withDisk) DGCat}
    {Y : MarkedDiagram ((morningAtlasContexts A k).obj ∘ phasedWordLabel)}

abbrev diskRestriction (Y : MarkedDiagram ((morningAtlasContexts A k).obj ∘ phasedWordLabel)) :
    MarkedDiagram phasedWordLabel :=
  (MarkedDiagram.pull phasedWordLabel (includeDisk A k)).obj Y

abbrev restrictMarks
    {X Y : MarkedDiagram ((morningAtlasContexts A k).obj ∘ phasedWordLabel)} (d : DerivedHom X Y) :
    DerivedHom (diskRestriction X) (diskRestriction Y) :=
  (MarkedDiagram.derives_pull phasedWordLabel (includeDisk A k)).map d

lemma forgetLabels_disk {X Y : MarkedDiagram ((morningAtlasContexts A k).obj ∘ phasedWordLabel)}
    (d : DerivedHom X Y) :
    forgetLabels (restrictMarks d) = (includeDisk A k).derivedPull (forgetLabels d) :=
  HoAction.same
    ((MarkedDiagram.derives_pull phasedWordLabel (includeDisk A k)).hoAction.trans
      (MarkedDiagram.derives_forget phasedWordLabel).hoAction)
    ((MarkedDiagram.derives_forget _).hoAction.trans (includeDisk A k).derivedPull) (by
      intros
      simp only [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho,
          PreservesCuts.derivedPull_ho]
      rfl) d

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK
open AnnularWords Skein.EnhancedSewing OAI.CategoryTheory.DG.MarkedDG

set_option genInjectivity false

structure ComparisonLift {X Y : MarkedDiagram phasedWordLabel}
    {P Q : CategoryTheory.BigradedDG.Morita.IndexedCategory (Word .lifted)}
    (d : DerivedHom X Y) (badge : (markedWords Y).indexed ⟶ Q.indexed)
    (goal : P.indexed ⟶ Q.indexed) where
  lift : P.indexed ⟶ (markedWords X).indexed
  objects_fixed : lift.obj = id
  ff : QuasiFullyFaithful lift
  commutes : lift ≫ mapMarkedWords d ≫ badge = goal

namespace ComparisonLift

variable {X X' Y : MarkedDiagram phasedWordLabel}
  {P Q : CategoryTheory.BigradedDG.Morita.IndexedCategory (Word .lifted)}
    {d : DerivedHom X Y} {badge : (markedWords Y).indexed ⟶ Q.indexed}
    {goal : P.indexed ⟶ Q.indexed}

def pick
    (h : ∃ f : P.indexed ⟶ (markedWords X).indexed,
      f.obj = id ∧ QuasiFullyFaithful f ∧ f ≫ mapMarkedWords d ≫ badge = goal) :
    ComparisonLift d badge goal :=
  ⟨_, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

def pre (b : ComparisonLift d badge goal) (j : DerivedHom X' X) [IsIso j]
    {d' : DerivedHom X' Y} (h : d' = j ≫ d) :
    ComparisonLift d' badge goal where
  lift := b.lift ≫ mapMarkedWords (inv j)
  objects_fixed := b.objects_fixed
  ff := by
    have : IsIso (mapMarkedWords (inv j)) := Evaluation.mapMarked_iso ..
    exact b.ff.comp (qff_of_iso _)
  commutes := by
    rw [assoc, ← assoc (mapMarkedWords _), ← mapMarkedWords_comp, h,
      IsIso.inv_hom_id_assoc, b.commutes]

end ComparisonLift
end Holonomy

end

end OAI.Geometry.ExoticSphere
