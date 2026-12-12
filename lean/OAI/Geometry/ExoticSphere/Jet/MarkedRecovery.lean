import OAI.Geometry.ExoticSphere.Jet.DiskAugmentation
import OAI.Geometry.ExoticSphere.Jet.DiskTransport
import OAI.Geometry.ExoticSphere.Jet.MarkedRealization
import OAI.Geometry.ExoticSphere.Jet.MatrixRealization

/-!
From the lifted comparison on words we recover a marked realization satisfying the gap and frame
conditions.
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

open OAI.RepresentationTheory.Graded
variable {J : Type} [SmallCategory J] [HasProjections J] {P : JetRealization.DiskOperations J}
variable {A B : MarkedDiagram P}

open MonoidalCategory AnnularWords JetBounds Skein.EnhancedSewing

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.QuasiFunctor.tensor

section

variable {I T : Type} {U : Morita.IndexedCategory I} {V : Morita.IndexedCategory T}

def withObjMap (f : U.indexed ⟶ V.indexed) (s : I → T) (h : f.obj = s) :
    Morita.QuasiFunctor U V s := h ▸ f.rep

lemma withObjMap_named (f : U.indexed ⟶ V.indexed) (s : I → T) (h : f.obj = s) :
    (withObjMap f s h).markedMap = f := by cases h; exact rep_marked f

lemma via_arrow {s t : I → T} (f : Morita.QuasiFunctor U V s) (g : Morita.QuasiFunctor U V t)
    (p : ∀ i, Morita.CohomologyIso V (s i) (t i))
    (h : Comparison f.markedMap g.markedMap (fun i => ArrowUnit.ofIso (p i))) :
    Nonempty (f.Comparison g fun i => (p i).val) := by
  obtain ⟨q, k, a⟩ := comparison_marked.mp h
  have : q = p := funext fun i => ArrowUnit.ofIso_inj (k i)
  exact this ▸ a

lemma gapAt_arrow {s : I → T} (f : Morita.QuasiFunctor U V s) (n : ℤ) (i j : I) :
    GapAt n f.markedMap i j ↔ Morita.ConeBound n (f.mapCohomology (i := i) (i' := j)) := by
  rw [GapAt]
  erw [show f.markedMap.map (i := i) (j := j) = f.mapCohomology from DFunLike.ext _ _
      (marked_map _)]

end

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {X : SplitDiagram J DGCat} {r : P.DiskDiagram D X}
variable {g : SegalComparison r}
variable {C : TensorModel} {f : C.dg.indexed ⟶ (X.obj P.one).marked}

abbrev pairClass (D : AnnularModel R b) (q : JetRealization.PhasedWord ×
      JetRealization.PhasedWord) :
    ArrowUnit (JetRealization.DiskOperations.annularCategory D).underlying :=
  ArrowUnit.ofIso ((D.model .lifted).tensorIso.app q.1 q.2)

lemma via_frame (h : Realization g.actual C f) :
    Comparison (((f ≫ r.K) ⊗ₘ (f ≫ r.K)) ≫ JetRealization.DiskOperations.multiply D)
      (canonicalProduct C ≫ f ≫ r.K) (pairClass D) := by
  obtain ⟨l, d, e, t, v, q⟩ := h.pair
  have e₀ : g.actual.splitMap ≫ (r.K ⊗ₘ r.K) ≫ JetRealization.DiskOperations.multiply D =
      g.actual.stackMap ≫ r.K := r.pair
  rw [← tensorHom_comp_tensorHom]
  erw [← e]
  erw [assoc, assoc, e₀, ← assoc, ← assoc]
  refine (v.post r.K).congr ?_
  rintro ⟨x, y⟩
  have u := v.representsIso (x, y)
  rw [comp_obj, Function.comp_apply, d, comp_obj, Function.comp_apply] at u
  erw [h.single] at u
  exact (congrArg r.K.arrowUnit (g.identity x y u (q _))).trans (r.maps_appendIso x y)

lemma includeWords_markedWords {x y} (v : (DiskWords D).cohomHom x y) :
    (includeWords D).monoidMap (ArrowMonoid.tag v) = ArrowMonoid.tag
      (A := (JetRealization.DiskOperations.annularCategory D).underlying)
      (i := (D.model .lifted).words.obj x) (j := (D.model .lifted).words.obj y) v :=
  (Hom.monoidMap_tag _ _).trans <| congrArg ArrowMonoid.tag <|
    (marked_map _ _).trans ((JetRealization.DiskOperations.annularCategory
          D).underlying.inclusion_apply _ _)

def Realization.recoverMarked (h : Realization g.actual C f)
    (m : Morita.QuasiFunctor C.dg (DiskWords D) id) (line : m.markedMap ≫ includeWords D = f ≫
        r.K) :
    JetBounds.DiskComparison C D where
  map := m
  compare x y := by
    rw [← gapAt_arrow, ← gapAt_post (includeWords_ff D), line, gapAt_post r.ff]
    exact h.gap x y
  tensor := by
    refine via_arrow
      (((intoDisk m).tensor (intoDisk m)).compose (R.binaryOp (stackingOperation b D.models.annulus .lifted)))
      (C.product.compose (intoDisk m)) (fun p : JetRealization.PhasedWord × JetRealization.PhasedWord =>
        (D.model .lifted).tensorIso.app p.1 p.2) ?_
    have e : (intoDisk m).markedMap = f ≫ r.K :=
      (marked_comp _ _).trans line
    rw [marked_comp, marked_comp, marked_box, e]
    exact via_frame h
  respects_forgetting {x y} u := by
    apply RepresentsMatrix.unique _ (h.evaluates u)
    have i :
        ArrowMonoid.Represents (r.marks.atWord x) (r.marks.atWord y)
          (f.monoidMap (ArrowMonoid.tag u)) := by
      have j := f.read (ArrowMonoid.represents_tag u)
      erw [h.single, h.single] at j
      exact j
    obtain ⟨v, k⟩ := i
    erw [← k]
    refine g.matrix x y v _ ?_
    refine (congrArg r.K.monoidMap k).trans ?_
    erw [← comp_monoidMap, ← line, comp_monoidMap, Hom.monoidMap_tag, marked_map]
    exact includeWords_markedWords _

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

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

open JetBounds

variable {A B : MarkedComparison.MarkedDiagram reflectedDisk}

lemma markedDiskMap_id (X : Holonomy.MarkedDiagram phasedWordLabel) :
    mapMarkedWords (𝟙 (Ho.of X)) = 𝟙 _ :=
  Evaluation.mapMarked_id ..

lemma markedDiskMap_square {X Y : Holonomy.MarkedDiagram phasedWordLabel} (f : X ⟶ Y)
    (h : MarkedDiagram.Plain f) :
    markedInclusion X ≫ strict (f.base.app diskMarking.one) = mapMarkedWords (ho f) ≫
      markedInclusion Y := by
  rw [mapMarkedWords, Evaluation.mapMarked_ho]
  apply wordEvaluation.square
  intro i
  change MarkedDiagram.classOf phasedWordLabel (wordLabel diskMarking.one i) f = 1
  unfold wordLabel
  split
  · exact MarkedDiagram.classOf_vacuum ..
  · exact h _

namespace MarkedDiagram

abbrev markedWords (A : MarkedComparison.MarkedDiagram reflectedDisk) :=
  markWords A.labelLifts.label

abbrev wordCategory (A : MarkedComparison.MarkedDiagram reflectedDisk) :=
  (Holonomy.markedWords A.markedWords).indexed

abbrev includeMarked (A : MarkedComparison.MarkedDiagram reflectedDisk) :
    A.wordCategory ⟶ A.unary :=
  markedInclusion A.markedWords

lemma includeMarked_obj (A : MarkedComparison.MarkedDiagram reflectedDisk) (x) :
    A.includeMarked.obj x = A.labelLifts.label x :=
  markWords_obj A.labelLifts.vacuum x

lemma includeMarked_ff (A : MarkedComparison.MarkedDiagram reflectedDisk) :
    QuasiFullyFaithful A.includeMarked :=
  markedInclusion_ff _

end MarkedDiagram

namespace Aligns

variable {m : A.X ⟶ B.X} (h : Aligns A B m)

def lift : A.markedWords ⟶ B.markedWords :=
  MarkedDiagram.arrow (((includeDirect_preservesCuts diskReflections).pull _).map m) (fun i => h.single i.1)

lemma square :
    A.includeMarked ≫ ComponentComparison.unary A B m = mapMarkedWords (ho h.lift) ≫
      B.includeMarked :=
  markedDiskMap_square h.lift (fun _ => rfl)

lemma lift_weakEquivalence (w : WeakEq m) : WeakEq h.lift := fun _ => w _

lemma lift_forgetMarking :
    forgetLabels (ho h.lift) = (includeDirect_preservesCuts diskReflections).derivedPull (ho m) :=
  (Homotopical.map_ho ..).trans (PreservesCuts.derivedPull_ho ..).symm

end Aligns

def Zigzag.lift :
    {A B : MarkedComparison.MarkedDiagram reflectedDisk} → Zigzag A B →
      DerivedHom A.markedWords B.markedWords
  | _, _, .fwd _ h _ => ho h.lift
  | _, _, .rev _ h w => (h.lift_weakEquivalence w).isoHo.inv
  | _, _, .comp a b => a.lift ≫ b.lift

lemma Zigzag.lift_forgetMarking (t : Zigzag A B) :
    forgetLabels t.lift = (includeDirect_preservesCuts diskReflections).derivedPull t.map := by
  induction t with
  | fwd m h _ => exact h.lift_forgetMarking
  | rev m h w =>
    rw [lift, Zigzag.map]
    have a :
        forgetLabels ((h.lift_weakEquivalence w).isoHo.inv) ≫
          (includeDirect_preservesCuts diskReflections).derivedPull (ho m) = 𝟙 _ := by
      erw [← h.lift_forgetMarking, ← forgetLabels_comp, (h.lift_weakEquivalence w).isoHo.inv_hom_id]
      exact Homotopical.map_id ..
    have b :
        (includeDirect_preservesCuts diskReflections).derivedPull (ho m) ≫
          (includeDirect_preservesCuts diskReflections).derivedPull w.isoHo.inv = 𝟙 _ := by
      erw [← HoAction.comp, w.isoHo.hom_inv_id]
      exact HoAction.id ..
    exact ((comp_id _).symm.trans
      ((congrArg (_ ≫ ·) b.symm).trans (assoc ..).symm)).trans
        ((congrArg (· ≫ _) a).trans (id_comp _))
  | comp _ _ i j =>
    rw [lift, Zigzag.map, forgetLabels_comp, i, j, HoAction.comp]

structure StrictRealization (A : MarkedComparison.MarkedDiagram reflectedDisk) (C : TensorModel)
    (f : C.dg.indexed ⟶ A.wordCategory) :
    Prop where
  obj : f.obj = id
  realizes : Realization A C (f ≫ A.includeMarked)

variable {C : TensorModel}

lemma Zigzag.transport (t : Zigzag A B) {f : C.dg.indexed ⟶ A.wordCategory}
    (c : StrictRealization A C f) :
    StrictRealization B C (f ≫ mapMarkedWords t.lift) := by
  induction t with
  | fwd m h g =>
    refine ⟨c.obj, ?_⟩
    rw [lift, assoc]
    erw [← h.square, ← assoc]
    exact c.realizes.post h fun i j => (gapAt_strict ..).mpr (g i j)
  | @rev A B m h w =>
    refine ⟨c.obj, Realization.lift h w ?_ ?_⟩
    · intro x
      change B.includeMarked.obj (f.obj x) = _
      rw [c.obj]
      exact B.includeMarked_obj _
    · erw [lift, assoc, h.square, assoc f,
          ← assoc (mapMarkedWords _), ← mapMarkedWords_comp, (h.lift_weakEquivalence w).isoHo.inv_hom_id, markedDiskMap_id, id_comp]
      exact c.realizes
  | comp t u i j =>
    rw [lift, mapMarkedWords_comp, ← assoc]
    exact j (i c)

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {X : SplitDiagram (ReflectionContexts diskReflections) DGCat}
  {r : reflectedDisk.DiskDiagram D X}
variable {e : SegalComparison r}

lemma StrictRealization.realize {f : C.dg.indexed ⟶ e.actual.wordCategory}
    (c : StrictRealization e.actual C f) :
    ∃ a : JetBounds.DiskComparison C D, f ≫ compareWords r = a.map.markedMap := by
  let m := withObjMap (f ≫ compareWords r) id c.obj
  have i : m.markedMap = f ≫ compareWords r := withObjMap_named ..
  have k : m.markedMap ≫ includeWords D = (f ≫ e.actual.includeMarked) ≫ r.K := by
    erw [i, assoc, compareWords_componentComparison, ← assoc]
    rfl
  exact ⟨c.realizes.recoverMarked m k, i.symm⟩

lemma Zigzag.realize (t : Zigzag A e.actual)
    {f : C.dg.indexed ⟶ A.wordCategory} (c : StrictRealization A C f) :
    ∃ a : JetBounds.DiskComparison C D, f ≫ mapMarkedWords t.lift ≫ compareWords r =
      a.map.markedMap := by
  rw [← assoc]
  exact (t.transport c).realize

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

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

open OAI.CategoryTheory.DG.UnmarkedDG

section
variable {X Y Z : MarkedDG} {f : X ⟶ Y} {k : U.obj Y ⟶ U.obj Z}
variable {n : ℤ}

lemma gap_pre (hf : MarkedDG.QuasiFullyFaithful f) (i j : X.Obj) :
    GapConditionAt n (U.map f ≫ k) i j ↔ GapConditionAt n k (f.obj i) (f.obj j) := by
  obtain ⟨g, rfl⟩ := U.map_surjective k
  rw [← U.map_comp, gapConditionAt_iff, gapConditionAt_iff]
  exact gapAt_pre hf

lemma gapCondition_post (k : U.obj Y ⟶ U.obj Z) [IsIso k] {h : U.obj X ⟶ U.obj Y} :
    GapCondition (h ≫ k) ↔ GapCondition h := by
  refine ⟨fun g => ?_, fun g => g.comp (gapCondition_iso k)⟩
  have u := g.comp (gapCondition_iso (inv k))
  rwa [assoc, IsIso.hom_inv_id, comp_id] at u

lemma gapCondition_pre {h : U.obj X ⟶ U.obj Y} [IsIso h] :
    GapCondition (h ≫ k) ↔ GapCondition k := by
  refine ⟨fun g => ?_, fun g => (gapCondition_iso h).comp g⟩
  have u := (gapCondition_iso (inv h)).comp g
  rwa [IsIso.inv_hom_id_assoc] at u

lemma gap_post (k : U.obj Y ⟶ U.obj Z) [IsIso k] {h : U.obj X ⟶ U.obj Y}
    (i j : X.Obj) : GapConditionAt n (h ≫ k) i j ↔ GapConditionAt n h i j := by
  refine ⟨fun g => ?_, fun g => g.comp (gapConditionAt_iso n k)⟩
  have u := g.comp (gapConditionAt_iso n (inv k))
  rwa [assoc, IsIso.hom_inv_id, comp_id] at u

end

section
variable {J : Type} [SmallCategory J] [HasProjections J]
variable {A B : SplitDiagram J DGCat} {x y : J} {a : x ⟶ y}

lemma forgetAt_natural (f : DerivedHom A B) (h : Active a) :
    ForgetAt x f ≫ forgetMarks.map (B.map h) = forgetMarks.map (A.map h) ≫ ForgetAt y f := by
  refine Ho.naturality (forgetLabelsAt x) (forgetLabelsAt y) (fun Z => forgetMarks.map (Z.map h)) ?_
    f
  intro C D u
  change ForgetAt _ _ ≫ _ = _ ≫ ForgetAt _ _
  rw [forgetAt_ho, forgetAt_ho, ← forgetMarks.map_comp, ← forgetMarks.map_comp, u.natural]

lemma admissibleDegree_step (f : DerivedHom A B) (u : (A.obj x).Obj) (h : Active a)
    (w : WeakEq (A.map h)) (v : WeakEq (B.map h)) (g : AdmissibleDegree y ((A.map h).obj u) f) :
    AdmissibleDegree x u f := by
  have i : IsIso (forgetMarks.map (B.map h)) := strict_iso v
  constructor
  · rw [← gapCondition_post (forgetMarks.map (B.map h)), forgetAt_natural]
    have : IsIso (forgetMarks.map (A.map h)) := strict_iso w
    exact gapCondition_pre.mpr g.gapCondition
  · rw [← gap_post (forgetMarks.map (B.map h)), forgetAt_natural]
    exact (gap_pre ((dk_strict _).mpr w).qff _ _).mpr g.high

end

local notation "Ore" => (jetSlots diskAtlas)
variable {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}

section
open Skein.FramedFamily Skein.Cylinder
local notation "SkyD" => (AtlasContexts diskAtlas)

lemma admissibleDegree_all (h : JetRealization.InvertsReparametrizations Y)
    (f : DerivedHom Ore (unreflectedY Y))
    (g : AdmissibleDegree diskMarking.one LabelledWord.empty f) (x : SkyD) (e : arity x = 1) :
    AdmissibleDegree x LabelledWord.empty f := by
  let r : Topology.Prism.unit ⟶ x.prism := Topology.Prism.const _ (Topology.Prism.point _)
  refine admissibleDegree_step f _ (AtlasContexts.reparametrize ⟨x⟩ r).active
    (jetSlots_prismMap _ _) (h ⟨x⟩ _ r) ?_
  have s :
      ((Ore).map (AtlasContexts.reparametrize ⟨x⟩ r).active).obj LabelledWord.empty =
        LabelledWord.empty :=
    LabelledWord.tag_empty .lifted (slotIndices SkyD) _
  rw [s]
  change AdmissibleDegree (x.atP Topology.Prism.unit) LabelledWord.empty f
  rcases x with ⟨p, n, c⟩
  change Nat.card (Fin n) = 1 at e
  rw [Nat.card_fin] at e
  subst n
  have i : c = fun _ => () := funext fun i => Subsingleton.elim (α := Unit) ..
  subst c
  exact g

lemma unaryGap_of_admissibleDegree (h : JetRealization.InvertsReparametrizations Y) (f : DerivedHom Ore (unreflectedY Y))
    (g : AdmissibleDegree diskMarking.one LabelledWord.empty f) :
      CategoryTheory.FilteredDG.FilteredExtension.UnaryGap jetSlotsVac f := by
  intro Z F k _ i x e
  exact (admissibleDegree_ho _ _ _).mp (i ▸ (admissibleDegree_all h f g x e).post k)

end

abbrev markedJets : Holonomy.MarkedDiagram phasedWordLabel :=
  .mk Ore (fun i => diskMarking.single i.1)

lemma markedJets_obj (x : JetRealization.PhasedWord) :
    (markedInclusion markedJets).obj x = diskMarking.single x := by
  by_cases q : x.n = 0
  · rw [diskLabel_n q, markedInclusion_vacuum]
    have z : ((Ore).unit diskMarking.empty_slots).inv.obj () = LabelledWord.empty := by
      have := diskMarking.empty_slots
      exact Subsingleton.elim (α := LabelledWord .lifted (Slot diskMarking.zero)) ..
    refine Eq.trans ?_ (LabelledWord.point_empty diskMarking.slot.default).symm
    change ((Ore).map diskMarking.active_unit).obj (((Ore).unit diskMarking.empty_slots).inv.obj
        ()) = _
    rw [z]
    exact LabelledWord.tag_empty .lifted (slotIndices _) _
  · change MarkedDiagram.labelAt phasedWordLabel (wordLabel diskMarking.one x) markedJets = _
    rw [diskMark_nonempty _ x q]
    rfl

lemma dk_hits {U V : MarkedDG} {f : U ⟶ V} (h : QuasiFullyFaithful f)
    (r : EssentiallySurjective f) :
    DKEquivalence f where
  qff := h
  cover y := by
    obtain ⟨x, ⟨u⟩⟩ := r y
    exact ⟨x, _, ArrowUnit.representsIso_ofIso u.symm⟩

lemma like_rfl {V : MarkedDG} {x y : V.Obj} (e : x = y) : V.dg.bundled.Isomorphic x y := by
  cases e; exact ⟨Morita.CohomologyIso.refl V.dg x⟩

lemma markedJets_dk : DKEquivalence (markedInclusion markedJets) :=
  have := diskMarking.slot
  dk_hits (markedInclusion_ff markedJets) fun (y : LabelledWord .lifted (Slot diskMarking.one)) =>
    ⟨y.w, like_rfl ((markedJets_obj y.w).trans (LabelledWord.point_w ..))⟩

lemma sleep_markedDiskMap {X Z : Holonomy.MarkedDiagram phasedWordLabel} (d : DerivedHom X Z) :
    U.map (mapMarkedWords d) ≫ U.map (markedInclusion Z) =
    U.map (markedInclusion X) ≫ ForgetAt diskMarking.one (Holonomy.forgetLabels d) := by
  refine Ho.naturality (wordEvaluation.derivedEval (wordLabel diskMarking.one) ⋙ U)
    ((MarkedDiagram.derives_forget phasedWordLabel).lift ⋙ forgetLabelsAt diskMarking.one)
    (fun X => U.map (markedInclusion X)) ?_ d
  intro W V f
  change U.map (mapMarkedWords (ho f)) ≫ _ = _ ≫ ForgetAt diskMarking.one
    (Holonomy.forgetLabels (ho f))
  have i : Holonomy.forgetLabels (ho f) = ho f.base := Homotopical.map_ho ..
  rw [i, forgetAt_ho, mapMarkedWords, Evaluation.mapMarked_ho]
  change _ = _ ≫ U.map (wordEvaluation.evaluate.map f)
  rw [← U.map_comp, ← U.map_comp]
  exact (wordEvaluation.via _ _).unmarkedDG.symm

open JetBounds
variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {r : reflectedDisk.DiskDiagram D Y} (e : SegalComparison r)

include e

lemma markedInclusion_dk : DKEquivalence (markedInclusion (markedDiagramOfFrame r)) := by
  refine dk_hits (markedInclusion_ff _) fun i => ?_
  obtain ⟨x, h⟩ := e.actual.essentiallySurjective i
  refine ⟨x, ?_⟩
  have k : (markedInclusion (markedDiagramOfFrame r)).obj x = r.marks.atWord x :=
    markWords_obj r.marks.at_empty _
  rw [k]
  exact h

lemma admissibleDegree_marked (d : DerivedHom markedJets (markedDiagramOfFrame r))
    (low : ∀ i j, GapAt 2 (mapMarkedWords d) i j)
    (high : GapAt 3 (mapMarkedWords d) Word.nil Word.nil) :
    AdmissibleDegree diskMarking.one LabelledWord.empty (Holonomy.forgetLabels d) := by
  have := markedJets_dk.unmarkedDG
  have := (markedInclusion_dk e).unmarkedDG
  constructor
  · have u :
        GapCondition (U.map (markedInclusion markedJets) ≫ ForgetAt diskMarking.one
            (Holonomy.forgetLabels d)) := by
      rw [← sleep_markedDiskMap, gapCondition_post]
      exact GapCondition.of (fun x => ⟨x, like_rfl rfl⟩) low
    exact gapCondition_pre.mp u
  · have u :
        GapConditionAt 3 (U.map (markedInclusion markedJets) ≫ ForgetAt diskMarking.one
            (Holonomy.forgetLabels d)) Word.nil Word.nil := by
      rw [← sleep_markedDiskMap, gap_post, gapConditionAt_iff]
      exact high
    have v := (gap_pre markedJets_dk.qff _ _).mp u
    have i : (markedInclusion markedJets).obj Word.nil = LabelledWord.empty :=
      (markedJets_obj _).trans (LabelledWord.point_empty _)
    rwa [i] at v

theorem gapCondition_markedDiagram (h : JetRealization.InvertsReparametrizations Y)
    {L : CurrentCharacterization} (T : JetBounds.JetRealization L D)
    (d : DerivedHom markedJets (markedDiagramOfFrame r))
    (f : L.jet.dg.indexed ⟶ (markedWords markedJets).indexed)
    (o : f.obj = id) (ff : QuasiFullyFaithful f)
    (zip : f ≫ mapMarkedWords d ≫ compareWords r = T.map.markedMap) :
    CategoryTheory.FilteredDG.FilteredExtension.UnaryGap jetSlotsVac (Holonomy.forgetLabels d) := by
  have transfer (n i j) (g : Morita.ConeBound n (T.map.mapCohomology (i := i) (i' := j))) :
      GapAt n (mapMarkedWords d) i j := by
    rw [← gapAt_arrow, ← zip, gapAt_pre ff, gapAt_post (compareWords_ff _), o] at g
    exact g
  intro Z
  exact unaryGap_of_admissibleDegree h _ (admissibleDegree_marked e d (fun i j => transfer _ _ _ (T.compare i j))
    (transfer _ _ _ T.high))

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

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

open JetBounds

variable {A B : MarkedComparison.MarkedDiagram reflectedDisk}

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}
variable {F : reflectedDisk.DiskDiagram D Y}
variable {C : TensorModel} {Q : Morita.IndexedCategory JetRealization.PhasedWord}

section

variable {U V : Holonomy.MarkedDiagram phasedWordLabel}

def FactorsOnWords (goal : Q.indexed ⟶ (DiskWords D).indexed)
    (d : DerivedHom U (markedDiagramOfFrame F)) : Prop :=
  ∃ f : Q.indexed ⟶ (markedWords U).indexed, f.obj = id ∧ QuasiFullyFaithful f ∧
    f ≫ mapMarkedWords d ≫ compareWords F = goal

end

variable {e : SegalComparison F}

variable (w : ReflectionSign)

abbrev initialDiagram :=
  (filteredComparison jetGroupSplitting.reductiveAction
      (reflectionTwist diskReflections w)).markedDiagram reflectedDisk

lemma initialDiagram_realizationMap :
    (initialDiagram w).realizationMap = ho (reflectedJetMap diskReflections w) :=
  comparisonArrow_seed _ _ _ (filteredComparison jetGroupSplitting.reductiveAction
      (reflectionTwist diskReflections w)).spec

def initialComparison : markedJets ⟶ (initialDiagram w).markedWords :=
  MarkedDiagram.arrow (jetSlotsBlur diskReflections w) (fun _ => rfl)

lemma initialComparison_weakEquivalence : WeakEq (initialComparison w) :=
  have := jetSlotsBlur_iso diskReflections w
  WeakEq.iso (jetSlotsBlur diskReflections w)

lemma initialDiagram_unreflected :
    ho (frameSlotsStreak diskReflections .lifted) ≫ ho (jetSlotMap diskAtlas) ≫
      ho (jetSlotsBlur diskReflections w) =
      (includeDirect_preservesCuts diskReflections).derivedPull (initialDiagram w).realizationMap := by
  rw [← ho_comp, ← ho_comp, ← assoc, ← jetSlotsStreak_jetSlotMap diskReflections w, assoc,
      jetSlotsStreak_blur]
  erw [comp_id, initialDiagram_realizationMap]
  exact ((includeDirect_preservesCuts diskReflections).derivedPull_ho _).symm

def markedComparison (t : Zigzag (initialDiagram w) e.actual) :
    DerivedHom markedJets (markedDiagramOfFrame F) :=
  ho (initialComparison w) ≫ t.lift

lemma markedComparison_forgetMarking (t : Zigzag (initialDiagram w) e.actual) :
    Holonomy.forgetLabels (markedComparison w t) = ho (jetSlotsBlur diskReflections w) ≫
      (includeDirect_preservesCuts diskReflections).derivedPull t.map :=
  (forgetLabels_comp ..).trans (congrArg₂ (· ≫ ·) (Homotopical.map_ho ..) t.lift_forgetMarking)

lemma markedComparison_frame (t : Zigzag (initialDiagram w) e.actual) :
    ho (jetSlotMap diskAtlas) ≫ Holonomy.forgetLabels (markedComparison w t) =
      restrictedDiskComparison F e := by
  have := frameSlotsStreak_iso diskReflections .lifted
  have := (WeakEq.iso (frameSlotsStreak diskReflections .lifted)).isIso
  erw [← cancel_epi (ho (frameSlotsStreak diskReflections .lifted)), markedComparison_forgetMarking,
      restrictedDiskComparison_pull]
  erw [← assoc (ho (jetSlotMap diskAtlas)), ← assoc, initialDiagram_unreflected]
  exact (HoAction.comp ..).symm.trans (congrArg _ t.realizationMap)

lemma markedComparison_follows (t : Zigzag (initialDiagram w) e.actual) :
    ReflectionEquivariant (jetSlotsReflectionAction diskReflections w) (signedAction Y)
      (Holonomy.forgetLabels (markedComparison w t)) := by
  rw [markedComparison_forgetMarking]
  exact ReflectionEquivariant.comp _ _ _ (jetSlotsBlur_reflectionEquivariant diskReflections w)
    (reflectionContexts_reflectionEquivariant t.map)

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere
