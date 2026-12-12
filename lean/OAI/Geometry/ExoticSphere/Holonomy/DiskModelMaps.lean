import OAI.CategoryTheory.DG.RelativeResolution
import OAI.Geometry.ExoticSphere.Holonomy.ConnectedOperations
import OAI.Geometry.ExoticSphere.Holonomy.WordPartitions

/-!
Maps from active disk presentations to the discrete-slot model give matrix values on marked classes
compatible with erasure.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.DG.Truncation.ZeroCohomologyDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {I J : Type} [SmallCategory J] [HasProjections J]
variable {r : I → J} {X : MarkedDiagram r}

namespace ErasureComparison

structure ErasureSquare (X : MarkedDiagram r) where
  src : MarkedDiagram r
  tgt : MarkedDiagram r
  concentratedHoms : Truncation.StrictlySupported tgt.base
  west : src ⟶ X
  east : src ⟶ tgt
  ww : WeakEq west
  we : WeakEq east
  pw : MarkedDiagram.Plain west
  pe : MarkedDiagram.Plain east

variable (c : ErasureSquare X)

lemma bw (h : Truncation.LowerSupported X.base) : WeakEq (markedDiagram.map c.west) :=
  we c.ww h.cohomologicallySupported

lemma comparison_eq_east (h : Truncation.LowerSupported X.base) :
    markedComparison (X := c.src) (h.back (f := c.west.base) c.ww) =
      ho (markedDiagram.map c.east) ≫ ho (markedInclusion (X := c.tgt) c.concentratedHoms) ≫
        c.we.isoHo.inv := by
  rw [← assoc, ← markedComparison_markedInclusion c.east (h.back (f := c.west.base) c.ww),
    assoc, ← WeakEq.isoHo_hom c.we, Iso.hom_inv_id, comp_id]

lemma factor_through_left (h : Truncation.LowerSupported X.base) :
    markedComparison (X := X) h =
      (bw c h).isoHo.inv ≫ markedComparison (X := c.src) (h.back (f := c.west.base) c.ww) ≫
        ho c.west := by
  rw [markedComparison_natural _ _ h, ← WeakEq.isoHo_hom (bw c h), Iso.inv_hom_id_assoc]

open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.DG.Truncation.SupportCone

lemma exists_erasureSquare (h : Truncation.LowerSupported X.base) (P : MarkedDiagram r → Prop)
    (lift : ∀ (R : SplitDiagram J DGCat) (f : R ⟶ X.base),
      (∀ x, Function.Surjective (f.app x).obj) →
      ∃ a : ∀ i, (R.obj (r i)).Obj,
        (∀ i, (f.app (r i)).obj (a i) = X.label i) ∧
        P (MarkedDiagram.mk R a)) :
    ∃ c : ErasureSquare X, P c.src := by
  let R := (replacement J DGCat).obj X.base
  let f : R ⟶ X.base := augmentation.app X.base
  obtain ⟨a, fa, p⟩ := lift R f (fun x => (objectwiseTrivialFib_augmentation X.base x).1)
  let src : MarkedDiagram r := MarkedDiagram.mk R a
  let post := lexNonnegative.projectDiagram R
  let tgt : MarkedDiagram r := MarkedDiagram.mk _ (fun i => (post.app (r i)).obj (a i))
  have dry : Truncation.StrictlySupported tgt.base := fun _ => lexNonnegative.supported_reflection _
  exact ⟨⟨src, tgt, dry, MarkedDiagram.arrow f fa, MarkedDiagram.arrow post (fun _ => rfl),
    weakEq_augmentation X.base, truncation_of_replacement_we h, fun _ => rfl, fun _ => rfl⟩, p⟩

lemma nonempty_erasureSquare (h : Truncation.LowerSupported X.base) :
    Nonempty (ErasureSquare X) := by
  obtain ⟨c, _⟩ := exists_erasureSquare h (fun _ => True) (fun R f s =>
    ⟨fun i => (s _ (X.label i)).choose,
      fun i => (s _ (X.label i)).choose_spec, trivial⟩)
  exact ⟨c⟩

theorem preservesVacuum_thimble (h : Truncation.LowerSupported X.base) (i : I)
    (e : IsEmpty (Slot (r i))) :
    PreservesVacuum r i e (markedComparison (X := X) h) := by
  obtain ⟨c⟩ := nonempty_erasureSquare h

  rw [factor_through_left c, comparison_eq_east c h]
  refine PreservesVacuum.comp ?_ (PreservesVacuum.comp ?_ (preservesVacuum_plain c.pw))
  · exact Evaluation.TransportsId.rev (preservesVacuum_plain (markedDiagram_plain _ c.pw))
      (bw c h).isoHo.hom_inv_id
  exact (preservesVacuum_plain (markedDiagram_plain _ c.pe)).comp
    ((preservesVacuum_plain (markedInclusion_plain c.concentratedHoms)).comp
      (Evaluation.TransportsId.rev (preservesVacuum_plain c.pe) c.we.isoHo.hom_inv_id))

section

abbrev Tri := Option Bool

abbrev left : Tri := some false

abbrev right : Tri := some true

variable {t : Tri → J} {X : MarkedDiagram t}
    {p : t none ⟶ t left} {q : t none ⟶ t right}
    (k : Cuts p q)

abbrev Pair (X : MarkedDiagram t) : Prop :=
  (X.base.split k).obj (X.label none) = (X.label left, X.label right)

abbrev Joined {X Y : MarkedDiagram t} (a : DerivedHom X Y) : Prop :=
  MarkedDiagram.Joined t k (MarkedDiagram.projectLabel t none) (MarkedDiagram.projectLabel t left)
    (MarkedDiagram.projectLabel t right) a

lemma equip_pair (h : Truncation.LowerSupported X.base) (e : Pair k X) :
    ∃ c : ErasureSquare X, Pair k c.src := by
  apply exists_erasureSquare h
  intro R f sf
  obtain ⟨x, hx⟩ := sf _ (X.label none)
  let halves := (R.split k).obj x

  let a (i : Tri) : (R.obj (t i)).Obj :=
    match i with
    | none => x
    | some false => halves.1
    | some true => halves.2
  have w : ((f.app (t left)).obj halves.1, (f.app (t right)).obj halves.2) =
      (X.label left, X.label right) := by
    rw [← e, ← hx]
    exact congrArg (fun g => g.obj x) (f.split k).symm
  refine ⟨a, ?_, rfl⟩
  rintro (_|(_|_))
  · exact hx
  · exact congrArg Prod.fst w
  · exact congrArg Prod.snd w

lemma pair_markedDiagram (e : Pair k X) : Pair k (markedDiagram.obj X) := by
  unfold Pair
  change ((Truncation.zeroCohomologyDiagram.obj X.base).split k).obj _ = _
  rw [obj_split]
  exact e

lemma joined_plain {Y : MarkedDiagram t} {f : X ⟶ Y} (e : Pair k X) (l : MarkedDiagram.Plain f) :
    Joined k (ho f) :=
  MarkedDiagram.joined_ho _ _ _ _ _ _ e (l _) (l _) (l _)

lemma joined_pair (h : Truncation.LowerSupported X.base) (e : Pair k X) :
    Joined k (markedComparison (X := X) h) := by
  obtain ⟨c, z⟩ := equip_pair k h e
  have w := joined_plain k z c.pw
  have v := joined_plain k z c.pe
  have z' := pair_markedDiagram k z
  have w' := joined_plain k z' (markedDiagram_plain _ c.pw)
  have v' := joined_plain k z' (markedDiagram_plain _ c.pe)

  have m := joined_plain k v'.right (markedInclusion_plain c.concentratedHoms)
  rw [factor_through_left c, comparison_eq_east c h]
  exact (w'.rev (bw c h).isoHo.hom_inv_id).comp
    ((v'.comp (m.comp (v.rev c.we.isoHo.hom_inv_id))).comp w)

end

set_option maxHeartbeats 180000 in
lemma select {L : Type} (s : L → I)
    (x y z : L) {p : r (s x) ⟶ r (s y)} {q : r (s x) ⟶ r (s z)} (k : Cuts p q)
    {Y : MarkedDiagram r} (a : DerivedHom X Y) :
    MarkedDiagram.Joined (r ∘ s) k (MarkedDiagram.projectLabel _ x) (MarkedDiagram.projectLabel _ y)
      (MarkedDiagram.projectLabel _ z)
      ((MarkedDiagram.derives_select r s).map a) →
    MarkedDiagram.Joined r k (MarkedDiagram.projectLabel r (s x)) (MarkedDiagram.projectLabel r
        (s y)) (MarkedDiagram.projectLabel r (s z)) a :=
  (Evaluation.transportsId_pull _ _ _ (MarkedDiagram.derives_select r s) a).mp

theorem joined_thimble (h : Truncation.LowerSupported X.base)
    (x y z : I) {p : r x ⟶ r y} {q : r x ⟶ r z} (k : Cuts p q)
    (l : (X.base.split k).obj (X.label x) = (X.label y, X.label z)) :
    MarkedDiagram.Joined r k (MarkedDiagram.projectLabel r x) (MarkedDiagram.projectLabel r y)
      (MarkedDiagram.projectLabel r z)
      (markedComparison (X := X) h) := by
  let s : Tri → I
    | none => x
    | some false => y
    | some true => z
  let t := r ∘ s
  have a :
      Joined (t := t) k ((MarkedDiagram.derives_select r s).map (markedComparison (X := X) h)) := by
    rw [select_markedComparison]
    exact joined_pair k h l
  exact select s none left right k _ a

end ErasureComparison

open Skein.EnhancedSewing

theorem respectsSplits_thimble {h : PhaseMode} {M : MarkedDiagram (diskWordContext h)}
    (t : SplitsLabels M) (hf : Truncation.LowerSupported M.base) :
    RespectsSplits (markedComparison (X := M) hf) where
  preserves_empty := ErasureComparison.preservesVacuum_thimble ..
  preserves_joins c := ErasureComparison.joined_thimble _ _ _ _ _ (t c)

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.DG.Truncation.ZeroCohomologyDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

variable {I J : Type} [SmallCategory J] [HasProjections J]
variable {r : I → J} {X : MarkedDiagram r}

open OAI.CategoryTheory.BigradedDG OAI.Algebra.BigradedComplex
  OAI.RepresentationTheory.Graded.EntryTest
attribute [local irreducible] Cochain.coh

structure ActivePresentation (r : I → J) (x : J) where
  slot : I
  arrow : r slot ⟶ x
  active : Active arrow

namespace ActivePresentation

variable {x : J} {Y Z : MarkedDiagram r} (p q : ActivePresentation r x)

def pushMark : MarkedDiagram.Spot r x :=
  MarkedDiagram.transport r p.active (MarkedDiagram.projectLabel r p.slot)

abbrev imageObject (X : MarkedDiagram r) :=
  (X.base.map p.active).obj (X.label p.slot)

abbrev cyl (X : MarkedDiagram r) :=
  (X.base.obj x).homComplex (p.imageObject X) (q.imageObject X)

abbrev tag (u : Morita.Cohomology (p.cyl q X)) :=
  Truncation.ZeroCohomology.arrow (X.base.obj x) u

abbrev markedMap (a : DerivedHom X Y) : Morita.CohomologyMap (p.cyl q X) (p.cyl q Y) :=
  MarkedDiagram.call r p.pushMark q.pushMark a

theorem comp (a : DerivedHom X Y) (b : DerivedHom Y Z) (u : Morita.Cohomology (p.cyl q X)) :
    p.markedMap q (a ≫ b) u = p.markedMap q b (p.markedMap q a u) :=
  (MarkedDiagram.watch r x).mapClass_comp ..

theorem id (u : Morita.Cohomology (p.cyl q X)) :
    p.markedMap q (𝟙 _) u = u :=
  (MarkedDiagram.watch r x).mapClass_id ..

lemma transport_eq_one {f : X ⟶ Y} (k : MarkedDiagram.Plain f) :
    MarkedDiagram.classOf r p.pushMark f = 1 := by
  rw [pushMark, MarkedDiagram.classOf_transport, MarkedDiagram.classOf_projectLabel, k, map_one]

lemma markedMap_ho {f : X ⟶ Y} (k : MarkedDiagram.Plain f) (u : Morita.Cohomology (p.cyl q X)) :
    p.tag q (p.markedMap q (ho f) u) =
      Truncation.ZeroCohomology.arrow _ (mapH ((f.base.app x).map _ _) u) :=
  ((MarkedDiagram.watch r x).mapClass_plain _ _ _ _ (p.transport_eq_one k)
      (q.transport_eq_one k)).trans
    (Truncation.ZeroCohomology.strict_arrow ..)

abbrev classValue (u : Morita.Cohomology (p.cyl q X)) :
    Morita.Cohomology (p.cyl q (markedDiagram.obj X)) :=
  Truncation.ZeroCohomology.onClasses (X.base.obj x) u

lemma classValue_markedMap {f : X ⟶ Y} (k : MarkedDiagram.Plain f)
    (u : Morita.Cohomology (p.cyl q X)) :
    p.markedMap q (ho (markedDiagram.map f)) (p.classValue q u) = p.classValue q
      (p.markedMap q (ho f) u) := by
  refine ArrowMonoid.tag_inj (((p.markedMap_ho q (markedDiagram_plain _ k) _).trans ?_))
  have k' :=
    congrArg (Truncation.ZeroCohomology.arrowMonoidMap (Y.base.obj x)) (p.markedMap_ho q k u)
  unfold tag at k'
  rw [Truncation.ZeroCohomology.arrowMonoidMap_arrow,
      Truncation.ZeroCohomology.arrowMonoidMap_arrow, Truncation.ZeroCohomology.onClasses_map] at k'
  exact k'.symm

lemma classValue_pin (l : Truncation.StrictlySupported X.base) {u : Morita.Cohomology (p.cyl q X)}
    (gu : Morita.Homogeneous 0 u) :
    p.markedMap q (ho (markedInclusion l)) (p.classValue q u) = u :=
  ArrowMonoid.tag_inj ((p.markedMap_ho q (markedInclusion_plain l) _).trans
    (congrArg (Truncation.ZeroCohomology.arrow _) (Truncation.ZeroCohomology.inclusion_onClasses (l _) gu)))

lemma pin_case {f : X ⟶ Y} (k : MarkedDiagram.Plain f) (w : WeakEq f)
    (h : Truncation.LowerSupported X.base) (l : Truncation.StrictlySupported Y.base)
      {u : Morita.Cohomology (p.cyl q X)} (gu : Morita.Homogeneous 0 u) :
    p.markedMap q (markedComparison (X := X) h) (p.classValue q u) = u := by
  have := w.isIso
  have s : Function.Injective (p.markedMap q (ho f)) :=
    ((MarkedDiagram.watch r x).mapClass_bij _ _ _).1
  apply s
  rw [← comp, markedComparison_markedInclusion _ _ l, comp, classValue_markedMap _ _ k]
  exact p.classValue_pin q l ((p.markedMap q (ho f)).map_degree gu)

theorem thimble_classValue (h : Truncation.LowerSupported X.base)
    {u : Morita.Cohomology (p.cyl q X)} (gu : Morita.Homogeneous 0 u) :
    p.markedMap q (markedComparison (X := X) h) (p.classValue q u) = u := by
  obtain ⟨c⟩ := ErasureComparison.nonempty_erasureSquare h
  let a := c.ww.isoHo.inv
  have e : p.markedMap q (ho c.west) (p.markedMap q a u) = u := by
    rw [← comp, ← c.ww.isoHo_hom, Iso.inv_hom_id]
    exact p.id q u
  have h' : Truncation.LowerSupported c.src.base := h.back (f := c.west.base) c.ww
  rw [← e, ← classValue_markedMap _ _ c.pw, ← comp, ← markedComparison_natural _ h', comp,
    p.pin_case q c.pe c.we h' c.concentratedHoms ((p.markedMap q a).map_degree gu)]

theorem classValue_thimble (h : Truncation.LowerSupported X.base)
    (u : Morita.Cohomology (p.cyl q (markedDiagram.obj X))) :
    p.classValue q (p.markedMap q (markedComparison (X := X) h) u) = u := by
  obtain ⟨v, gv, rfl⟩ := Truncation.ZeroCohomology.onClasses_surj (A := X.base.obj x) u
  exact congrArg (p.classValue q) (p.thimble_classValue q h gv)

end ActivePresentation

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.DG.Truncation.ZeroCohomologyDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG
  OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded.EntryTest

variable {h : PhaseMode}

def admissibleDegrees : Truncation.SupportCone where
  contains d := d.1 ≤ 0 ∧ 0 ≤ d.2 ∧ (d.2 = 0 → d.1 = 0)
  zero := ⟨le_rfl, le_rfl, fun _ => rfl⟩
  add := by
    simp only [Prod.fst_add, Prod.snd_add]
    omega

lemma lowerSupported_of_essentialImage {J : Type} [SmallCategory J] [HasProjections J]
    {X : SplitDiagram J DGCat}
    (hx : ∀ x, admissibleDegrees.CohomologicallySupported (X.obj x)) :
      Truncation.LowerSupported X := by
  intro x
  refine (hx x).mono ?_
  rintro d ⟨_, hq, h⟩
  rcases eq_or_lt_of_le hq with e|e
  · exact Or.inl (Prod.ext (h e.symm) e.symm)
  · exact Or.inr e

open AtlasContexts

lemma there_spheres {A : Atlas} {X : SplitDiagram (AtlasContexts A) DGCat}
    {p : Truncation.SupportCone}
    (s : X.Segal) (hx : (contextEnvironment A).IsLocal X.activeCat)
    (hs : ∀ i, p.CohomologicallySupported (X.obj (singleContext A i))) (x : AtlasContexts A) :
    p.CohomologicallySupported (X.obj x) := by
  have part (P : Topology.Prism) (i) : p.CohomologicallySupported (X.obj (one P i)) :=
    (hs i).back (f := X.map (active_step (one P i) (Topology.Prism.const _ P.point)))
      (((here_iff _).mp hx _ _).1)

  have allP (P : Topology.Prism) (n) (l : Fin n → A.Label) :
      p.CohomologicallySupported (X.obj (list P l)) := by
    induction n with
    | zero =>
      have e : IsEmpty (Slot (list (g := false) P l)) := inferInstanceAs (IsEmpty (Fin 0))
      exact p.supported_unit.cohomologicallySupported.back (WeakEq.iso (X.unit e).hom).1
    | succ n ih =>
      exact ((part _ _).tensor (ih _)).back (s (front l)).1
  exact allP x.prism _ x.label

abbrev diskContext := singleContext diskAtlas ()

abbrev diskPalette (h : PhaseMode) :=
  LabelledWord.wordRepresentations h (slotIndices (AtlasContexts diskAtlas))

lemma segal_frameSlots (h : PhaseMode) : (frameSlots diskAtlas h).Segal :=
  (diskPalette h).scalarDiagram_segal (fun {_ _ _ _ _} c => LabelledWord.tag_surjective _ _ c)

structure DiskModelComparison (X : MarkedDiagram (diskWordContext h)) where
  segal : X.base.Segal
  localCondition : (contextEnvironment diskAtlas).IsLocal X.base.activeCat
  hereFrameSlots : (contextEnvironment diskAtlas).IsLocal (frameSlots diskAtlas h).activeCat
  disk_in_image : admissibleDegrees.CohomologicallySupported (X.base.obj diskContext)
  splitsLabels : SplitsLabels X
  labeling : (diskPalette h).ScalarRealization X.base
  clear (s t : (X.base.obj diskContext).Obj) : labeling.FullyFaithful s t
  label_key (s) : labeling.label (X.label s) = s.indexedLabels

namespace DiskModelComparison
variable {X : MarkedDiagram (diskWordContext h)} (S : DiskModelComparison X)

include S in
lemma obj_in_essentialImage (x) : admissibleDegrees.CohomologicallySupported (X.base.obj x) :=
  there_spheres S.segal S.localCondition (fun _ => S.disk_in_image) x

include S in
lemma lowerSupported : Truncation.LowerSupported X.base :=
  lowerSupported_of_essentialImage S.obj_in_essentialImage

def markedMap : markedDiagram.obj X ⟶ markedDiskSlots h :=
  MarkedDiagram.arrow (S.labeling.zeroComparison S.segal) S.label_key

theorem plain : MarkedDiagram.Plain S.markedMap := fun _ => rfl

lemma onto : Function.Surjective (S.labeling.label (x := diskContext)) := by
  intro y
  change LabelledWord h (Fin 1) at y
  by_cases e : y.w.n = 0
  · obtain ⟨f, _⟩ := AtlasContexts.routes_exist
      (x := ⟨diskWordContext h (.nil h)⟩) (y := ⟨diskContext⟩) Fin.elim0
    refine ⟨(X.base.map f.active).obj (X.label (.nil h)), ?_⟩
    rw [← S.labeling.map_label, S.label_key]
    have d : (DiskWords.nil h).indexedLabels = .empty :=
      (DiskWords.placedWordPattern ..).agree (DiskWords.emptyPattern ..)
    rw [d]
    exact (LabelledWord.tag_empty ..).trans (LabelledWord.eq_empty e).symm
  · let b : nonemptyWord h := ⟨y.w, e⟩
    have d : (DiskWords.one b).indexedLabels = y :=
      ((DiskWords.placedWordPattern ..).agree (DiskWords.singletonPattern ..)).trans
        (LabelledWord.ext rfl (fun _ => rfl) (fun _ => Subsingleton.elim (α := Fin 1) ..))
    exact ⟨X.label (.one b), (S.label_key _).trans d⟩

lemma we : WeakEq S.markedMap := by
  change WeakEq (S.labeling.zeroComparison S.segal)
  apply AtlasContexts.test_spheres _ _ S.hereFrameSlots
    (Truncation.ZeroCohomologyDiagram.segal S.segal S.lowerSupported.cohomologicallySupported) (segal_frameSlots h)
  · intro i
    refine ⟨S.labeling.zeroComparison_ff _ S.clear, ?_⟩
    intro y
    obtain ⟨s, rfl⟩ := S.onto y
    exact ⟨s, .refl _ _⟩
  · rw [here_iff]
    intro a b f x
    exact Truncation.ZeroCohomology.we (S.lowerSupported.cohomologicallySupported _)
      ((here_iff _).mp S.localCondition f x)

lemma markedMap_respectsSplits : RespectsSplits (ho S.markedMap) := by
  apply respectsSplits_plain _ S.plain
  intro s t u p q c
  change ((Truncation.zeroCohomologyDiagram.obj X.base).split c.arrow).obj _ = _
  rw [obj_split]
  exact S.splitsLabels c

def liftAlongPaths : DerivedHom (markedDiskSlots h) X :=
  S.we.isoHo.inv ≫ markedComparison S.lowerSupported

/-- Disk comparison proper. -/
def comparisonMap : DerivedHom (markedDiskPaths h) X :=
  (diskCospan h).send ≫ S.liftAlongPaths

lemma liftAlongPaths_respectsSplits : RespectsSplits S.liftAlongPaths :=
  (show RespectsSplits S.we.isoHo.inv from
   ⟨Evaluation.TransportsId.rev S.markedMap_respectsSplits.preserves_empty S.we.isoHo.hom_inv_id,
    fun c => (S.markedMap_respectsSplits.preserves_joins c).rev S.we.isoHo.hom_inv_id⟩).comp
     (respectsSplits_thimble S.splitsLabels S.lowerSupported)

lemma comparisonMap_respectsSplits : RespectsSplits S.comparisonMap :=
  (respectsSplits_diskCospan h).comp S.liftAlongPaths_respectsSplits

variable {x : AtlasContexts diskAtlas} (p q : ActivePresentation (diskWordContext h) x)
attribute [local irreducible] Cochain.coh

lemma pipe_markedMap_zip (u : Morita.Cohomology (p.cyl q (markedDiskSlots h))) :
    p.markedMap q (ho S.markedMap)
      (p.classValue q (p.markedMap q S.liftAlongPaths u)) = u := by
  rw [liftAlongPaths, ActivePresentation.comp, ActivePresentation.classValue_thimble,
    ← ActivePresentation.comp, ← S.we.isoHo_hom, Iso.inv_hom_id]
  exact p.id q u

lemma pipe_peak (u : Morita.Cohomology (p.cyl q (markedDiskPaths h))) :
    p.markedMap q (ho (diskCospan h).right)
      (p.markedMap q (ho S.markedMap) (p.classValue q (p.markedMap q S.comparisonMap u))) =
      p.markedMap q (ho (diskCospan h).left) u := by
  rw [comparisonMap, ActivePresentation.comp, pipe_markedMap_zip, ← ActivePresentation.comp,
      ComparisonCospan.ofBasePhase]

end DiskModelComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.DG.Truncation.ZeroCohomologyDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000
set_option genInjectivity false
attribute [local instance] DGCat.relativeDK

open Skein.EnhancedSewing OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG
  OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded.EntryTest

variable {h : PhaseMode}

attribute [local irreducible] Cochain.coh

section

variable {I J : Type} [SmallCategory J] [HasProjections J] {r : I → J} {x : J}
  (p q : ActivePresentation r x)
  {X Y Z : MarkedDiagram r}

lemma ActivePresentation.imageObject_map {f : X ⟶ Y} (k : MarkedDiagram.Plain f) :
    (f.base.app x).obj (p.imageObject X) = p.imageObject Y :=
  ArrowUnit.representsIso_one.mp (by
    rw [← p.transport_eq_one k]
    exact (MarkedDiagram.watch r x).say p.pushMark f)

lemma tagged_comp {f : X ⟶ Y} {g : Y ⟶ Z} (l : MarkedDiagram.Plain f) (r : MarkedDiagram.Plain g)
    (u : Morita.Cohomology (p.cyl q X)) :
    p.tag q (p.markedMap q (ho g) (p.markedMap q (ho f) u)) =
    Truncation.ZeroCohomology.arrow _ (mapH ((g.base.app x).map _ _)
        (mapH ((f.base.app x).map _ _) u)) := by
  rw [p.markedMap_ho q r]
  have s := congrArg (MarkedDG.strict (g.base.app x)).monoidMap (p.markedMap_ho q l u)
  unfold ActivePresentation.tag at s
  rw [Truncation.ZeroCohomology.strict_arrow, Truncation.ZeroCohomology.strict_arrow] at s
  exact s

end

namespace DiskModelComparison
variable {X : MarkedDiagram (diskWordContext h)} (S : DiskModelComparison X)
variable {x : AtlasContexts diskAtlas} (p q : ActivePresentation (diskWordContext h) x)

abbrev erasePaths :=
  (mapDiagram (frameGroupSplitting h) (NowhereZero.none _) (forgetPaths diskAtlas_decomposable)).app x

abbrev forgetPathsAt :=
  (toFrameDiagram h (discreteSlots (AtlasContexts diskAtlas)) (NowhereZero.none _)).app x

lemma left_app :
    (diskCospan h).left.base.app x = erasePaths (h := h) (x := x) :=
  id_comp (erasePaths (x := x) (h := h))

lemma map_label_eq_key :
    (erasePaths (x := x) (h := h)).obj (p.imageObject (markedDiskPaths h)) =
      S.labeling.label (p.imageObject X) := by
  have a := p.imageObject_map (f := (diskCospan h).left) (fun _ => rfl)
  have b := p.imageObject_map (f := (diskCospan h).right) (fun _ => rfl)
  have c := p.imageObject_map S.plain
  rw [left_app] at a
  exact (a.trans b.symm).trans c.symm

abbrev matrixOfClass (v : Morita.Cohomology (p.cyl q X)) :=
  chainMap (((S.labeling.zeroComparison S.segal).app x).map _ _)
    (Truncation.ZeroCohomology.projectionH _ v)

lemma press_zip (v : Morita.Cohomology (p.cyl q X)) :
    mapH ((S.markedMap.base.app x).map _ _) (p.classValue q v) =
      (((diskPalette h).scalarCategory x).homComplex _ _).cl (S.matrixOfClass p q v)
        (((diskPalette h).concentrated x).differential_eq_zero _) := by
  unfold ActivePresentation.classValue
  rw [Truncation.ZeroCohomology.onClasses_eq]
  rfl

lemma class_eq_of_lift (u : Morita.Cohomology (p.cyl q (markedDiskPaths h))) :
    Truncation.ZeroCohomology.arrow _ (mapH ((erasePaths (x := x) (h := h)).map _ _) u) =
      Truncation.ZeroCohomology.arrow _ (mapH ((forgetPathsAt (x := x) (h := h)).map _ _)
        ((((diskPalette h).scalarCategory x).homComplex _ _).cl (S.matrixOfClass p q
              (p.markedMap q S.comparisonMap u))
          (((diskPalette h).concentrated x).differential_eq_zero _))) := by
  have a := congrArg (p.tag q) (S.pipe_peak p q u)
  rw [tagged_comp _ _ S.plain (fun _ => rfl), S.press_zip, p.markedMap_ho q (by intro; rfl),
      left_app] at a
  exact a.symm

end DiskModelComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere
