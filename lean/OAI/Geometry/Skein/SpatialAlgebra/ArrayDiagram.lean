import OAI.CategoryTheory.DG.MarkedRealization
import OAI.CategoryTheory.DG.PointwiseSplitExtension
import OAI.Geometry.Skein.CouponArray.ProfileFunctor
import OAI.Geometry.Skein.SpatialAlgebra.AlgebraOfDiagram

/-!
Rectilinear spatial operations determine a diagram on marked arrays by pullback along the profile
functor.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG CouponArray

universe w
variable {v : ArrayAction} {H : Decoration} {A B : SpatialAlgebra.Algebra (Rectangles H)}
variable {x y z : MarkedArrays v H} {F : LaxLabels.{w} MarkedDG}

namespace Algebra
variable (A)

abbrev InputLabels (x : MarkedArrays v H) (F : LaxLabels.{w} MarkedDG) :=
  ∀ i, F.obj (A.cat (x.color i))

private def tensorAt (x : MarkedArrays v H) :
    PointedDiagram ((MarkedArrays.cellIndex v H).mark x) MarkedDG :=
  (A.tensorInputs x.color).pointedDiagram (fun i hi => (A.cat (x.color i)).point (x.mark i hi))

private lemma strong_tensorAt (x : MarkedArrays v H) : (A.tensorAt x).Strong :=
  IndexedTensor.strong_pointedDiagram ..

def componentAction (f : x ⟶ y) (j : y.Cells) :
    SupportedMap (A.tensorInputs x.color).diagram (A.cat (y.color j)) :=
  (A.partialAction (f.cellOp j)).pre
    ((A.tensorInputs _).map (A.tensorInputs _) (fun i => A.pull (x.color i) f.base))

lemma componentAction_scope (f : x ⟶ y) (j) :
    (A.componentAction f j).support = (MarkedArrays.cellIndex v H).preimage f {j} := by
  ext i
  rw [componentAction, SupportedMap.pre_support, partialAction_scope, MarkedSlots.preimage_single]
  exact f.used ..

lemma componentAction_toArrow (f : x ⟶ y) (j) (a : A.InputLabels x F) :
    (A.componentAction f j).evalLabels F a =
      (A.partialAction (f.cellOp j)).evalLabels F (fun i => F.map (A.pull (x.color i) f.base)
          (a i)) :=
  SupportedMap.pre_evalLabels ..

lemma componentAction_evalLabels (f : x ⟶ y) (j) (a : x.Cast) :
    (A.componentAction f j).evalLabels MarkedDG.objectLabels a = f.actOnLabels a j := by
  rw [componentAction_toArrow]
  change (A.partialAction (f.cellOp j)).evalLabels MarkedDG.objectLabels
    (fun i => (A.pull (x.color i) f.base).obj (a i)) = _
  simp only [A.pull_obj, partialAction_evaluate]
  rfl

private lemma objectsEquiv (f : x ⟶ y) (j) (hj : j ∈ y.M) :
    (A.tensorAt x).fillMarked.substitute (A.componentAction f j) =
      SupportedMap.ofPoint _ ((A.tensorAt y).point j hj) := by
  apply SupportedMap.ext_eval
  intro F a
  rw [SupportMap.substitute_eval, SupportedMap.ofPoint_eval]
  have e : (A.componentAction f j).evalLabels F (fun i => F.labelOfObj (x.fill i)) =
      F.labelOfObj (X := A.cat (y.color j)) (y.mark j hj) := by
    rw [SupportedMap.evalLabels_constObj, componentAction_evalLabels, f.fits_actOnLabels x.fits j hj]
  apply Eq.trans _ e
  apply (A.tensorInputs x.color).eval_congr
  rw [componentAction_scope]
  intro i hi
  have mi := f.locked (((MarkedArrays.cellIndex v H).preimage_single f i j).mp hi) hj
  rw [IndexedTensor.input_var, x.fits i mi, ← SupportMap.substitute_eval]
  change ((A.tensorAt x).fillMarked.substitute ((A.tensorAt x).var i)).eval a = _
  rw [PointedDiagram.fillMarked_var _ _ mi, SupportedMap.ofPoint_eval]
  rfl

lemma componentAction_id (x : MarkedArrays v H) (i) :
    A.componentAction (𝟙 x) i = (A.tensorInputs x.color).var i := by
  apply SupportedMap.ext_evalLabels
  intro F a
  erw [componentAction_toArrow, MarkedArrays.Hom.cellOp_id, partialAction_var,
      SupportedMap.var_evalLabels, SupportedMap.var_evalLabels]
  erw [A.pull_id, F.map_id]

lemma componentAction_comp (f : x ⟶ y) (g : y ⟶ z) (j) (d) :
    A.componentAction (f ≫ g) j = (A.tensorInputs y.color).substitute (A.componentAction f) d
      (A.componentAction g j) := by
  apply SupportedMap.ext_evalLabels
  intro F a
  rw [componentAction_toArrow, MarkedArrays.Hom.cellOp_comp, partialAction_sub,
      SupportedMap.sub_evalLabels,
      SupportedMap.sub_evalLabels, componentAction_toArrow]
  congr 1
  funext i
  rw [componentAction_toArrow, (A.partialAction_pull _ _).evalLabels]
  simp only [MarkedArrays.base_comp, A.pull_comp, F.map_comp]
  rfl

private lemma coherent (v : ArrayAction) :
    MarkedDiagram.Coherent (s := MarkedArrays.cellIndex v H) (A.tensorAt) A.strong_tensorAt
      (@componentAction v H A) where
  scope := A.componentAction_scope
  point := A.objectsEquiv
  id := A.componentAction_id
  comp := A.componentAction_comp

def contextAction (v : ArrayAction) : MarkedDiagram (MarkedArrays.cellIndex v H) MarkedDG :=
  .buildStrong _ _ _ (A.coherent v)

lemma strong_contextAction (v : ArrayAction) : (A.contextAction v).Strong :=
  A.strong_tensorAt

lemma contextAction_op (f : x ⟶ y) (j) : ((A.contextAction v).map f).op j = A.componentAction f j :=
  MarkedDiagram.buildStrong_op ..

variable {A}
namespace Hom

lemma componentAction_sq (k : A ⟶ B) (f : x ⟶ y) (j) :
    (A.componentAction f j).CommSquare (B.componentAction f j) (fun i => k.app (x.color i))
      (k.app (y.color j)) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro F a
  rw [componentAction_toArrow, componentAction_toArrow, (k.partialAction_sq _).evalLabels]
  simp only [← F.map_comp, k.natural]

private lemma compatible (k : A ⟶ B) (v : ArrayAction) :
    MarkedDiagram.Compatible (A := A.contextAction v) (B.strong_contextAction v)
      (fun x i => k.app (x.color i)) where
  point x i hi := MarkedDG.point_ext (k.obj _ _)
  op {x y} f j := by
    rw [contextAction_op, contextAction_op]
    change _ = (B.tensorInputs x.color).substitute
      (fun i => ((A.tensorInputs x.color).var i).post (k.app _)) _ (B.componentAction f j)
    apply SupportedMap.ext_evalLabels
    intro F a
    rw [SupportedMap.post_evalLabels, SupportedMap.sub_evalLabels,
        (k.componentAction_sq f j).evalLabels]
    simp only [SupportedMap.post_evalLabels, SupportedMap.var_evalLabels]

def contextAction (k : A ⟶ B) (v : ArrayAction) : A.contextAction v ⟶ B.contextAction v :=
  MarkedDiagram.lift _ _ (k.compatible v)

lemma contextAction_letter (k : A ⟶ B) (x : MarkedArrays v H) (i) :
    (k.contextAction v).singleton x i = k.app (x.color i) :=
  MarkedDiagram.lift_singleton ..

end Hom

end Algebra

namespace Algebra
open CouponArray.MarkedContext

/-! ## Computing active arrows -/
variable (A)
variable {d e : MarkedContext v H}

private def missingInputs (f : d ⟶ e) :=
  (MarkedArrays.cellIndex v H).preimage f.base e.subset \ f.domain

private lemma marked (f : d ⟶ e) : missingInputs f ⊆ d.base.M :=
  fun _ hi => (f.markedCompl hi.1).resolve_left hi.2

open Classical in
private def extendLabels (f : d ⟶ e) (a : A.InputLabels d.base F) : A.InputLabels d.base F :=
  fun i => if i ∈ missingInputs f then F.labelOfObj (d.base.fill i) else a i

def outputLabels (f : d ⟶ e) (a : A.InputLabels d.base F) : A.InputLabels e.base F :=
  fun j => (A.componentAction f.base j).evalLabels F (A.extendLabels f a)

lemma outputLabels_proj (d : MarkedContext v H) (a : A.InputLabels d.base F)
    (T) (h : T ⊆ d.subset) : A.outputLabels (d.proj T h) a = a := by
  have em : missingInputs (d.proj T h) = ∅ := by
    change (MarkedArrays.cellIndex v H).preimage (𝟙 d.base) T \ T = ∅
    rw [MarkedSlots.preimage_id, Set.sdiff_self]
  funext i
  change (A.componentAction (𝟙 d.base) i).evalLabels F _ = _
  rw [componentAction_id, SupportedMap.var_evalLabels]
  simp [extendLabels, em]

private lemma stub_toArrow (f : d ⟶ e) (a : A.InputLabels d.base F)
    (i) (hi : i ∈ (MarkedArrays.cellIndex v H).preimage f.base e.subset) :
    (A.partialAction (d.cellTerm f.domain f.sub i)).evalLabels F (fun k => a (d.selectedCell k)) =
      A.extendLabels f a i := by
  rw [extendLabels]
  by_cases hup : i ∈ f.domain
  · obtain ⟨k, rfl⟩ := d.selectedCell_exists (f.sub hup)
    rw [cellTerm_selectedCell _ _ _ _ hup, partialAction_var, SupportedMap.var_evalLabels,
      ite_eq_right (show d.selectedCell k ∉ missingInputs f from fun u => u.2 hup)]
  · rw [cellTerm_null _ _ _ hup, ite_eq_left (show i ∈ missingInputs f from ⟨hi, hup⟩)]
    let n := Operation.null d.profile.colors (d.base.fill i)
    have hs : (A.partialAction n).support = ∅ := A.partialAction_scope n
    rw [(A.partialAction n).eq_constObj (fun k => d.base.fill (d.selectedCell k)) hs,
      SupportedMap.constObj_evalLabels, partialAction_evaluate]
    rfl

lemma outputLabels_component (f : d ⟶ e) (a : A.InputLabels d.base F) (k : e.Pos) :
    (A.partialAction (operation f k)).evalLabels F
        (fun i => F.map (A.pull (d.profile.colors i) f.base.base) (a (d.selectedCell i))) =
      A.outputLabels f a (e.selectedCell k) := by
  rw [outputLabels, componentAction_toArrow, operation, partialAction_sub,
      SupportedMap.sub_evalLabels]
  apply SupportedMap.evalLabels_congr
  rw [partialAction_scope]
  intro i hi
  erw [← (A.partialAction_pull _ _).evalLabels F (fun j => a (d.selectedCell j)),
    A.stub_toArrow f a i ⟨_, (f.base.used ..).mp hi, e.in_selectedCell k⟩]

private def mask (f : d ⟶ e) : MarkedArrow (MarkedArrays.cellIndex v H) d.base e.base :=
  ⟨f.base, missingInputs f, marked f⟩

private lemma extendLabels_objectsEquiv (f : d ⟶ e) (a : A.InputLabels d.base F) :
    (((A.contextAction v).pointedDiagram d.base).fill _ (marked f)).act
      ((A.tensorInputs _).input a) =
      (A.tensorInputs _).input (A.extendLabels f a) := by
  apply (A.tensorInputs d.base.color).input_ext
  intro i
  rw [IndexedTensor.input_var, extendLabels, ← SupportMap.substitute_eval]
  change ((PointedDiagram.fill _ _ _).substitute (((A.contextAction v).pointedDiagram d.base).var
        i)).eval _ = _
  split
  next h =>
    rw [PointedDiagram.fill_var_mem (hi := h), SupportedMap.ofPoint_eval,
        d.base.fits i (marked f h)]
    rfl
  next h =>
    rw [PointedDiagram.fill_var_notMem (hi := h)]
    exact (A.tensorInputs _).input_var a i

private lemma outputLabels_send (f : d ⟶ e) (a : A.InputLabels d.base F) :
    ((A.contextAction v).send (mask f)).act ((A.tensorInputs _).input a) =
      (A.tensorInputs _).input (A.outputLabels f a) := by
  rw [MarkedDiagram.send, SupportMap.comp_act]
  erw [extendLabels_objectsEquiv]
  apply (A.tensorInputs e.base.color).input_ext
  intro i
  rw [IndexedTensor.input_var, ← SupportMap.substitute_eval]
  change (((A.contextAction v).map f.base).op i).eval _ = _
  rw [contextAction_op]
  rfl

lemma contextAction_map {f : d ⟶ e} (h : Active f) (a : A.InputLabels d.base F) :
    F.map ((A.contextAction v).splitDiagram.map h) (((A.tensorInputs _).input a).get d.subset) =
      ((A.tensorInputs _).input (A.outputLabels f a)).get e.subset := by
  let g : (⟨d⟩ : ActiveCat (MarkedContext v H)) ⟶ ⟨e⟩ := ⟨f, h⟩
  have s : (mask f).scope e.subset = d.subset := by
    change (MarkedArrays.cellIndex v H).preimage f.base e.subset \ missingInputs f = _
    rw [missingInputs, (SlotSubset.active_iff _).mp h]
    exact MarkedArrow.canonical_scope g
  change F.map ((A.contextAction v).activeCatMap g) _ = _
  erw [(A.contextAction v).activeCatMap_of_markedArrow g (mask f) rfl s, SupportMap.map_eval,
      outputLabels_send]

variable {A}
namespace Hom

lemma subsetDiagram_contextAction (k : A ⟶ B) (x : MarkedArrays v H) :
    (k.contextAction v).subsetDiagram x = (A.tensorInputs _).map (B.tensorInputs _)
      (fun i => k.app (x.color i)) := by
  apply (B.tensorInputs x.color).hom_ext
  intro i
  rw [IndexedTensor.singletonMap, IndexedTensor.singletonMap, IndexedTensor.map_app_singletonIso,
      ← k.contextAction_letter x i]
  exact (k.contextAction v).splitDiagram_singleton x i

lemma contextAction_app (k : A ⟶ B) (d : MarkedContext v H) (a : A.InputLabels d.base F) :
    F.map ((k.contextAction v).splitDiagram.app d) (((A.tensorInputs _).input a).get d.subset) =
      ((B.tensorInputs _).input (fun i => F.map (k.app _) (a i))).get d.subset := by
  change (((A.tensorInputs _).input a).push ((k.contextAction v).subsetDiagram d.base)).get
    d.subset = _
  erw [subsetDiagram_contextAction, IndexedTensor.push_map]
  simp

end Hom
end Algebra

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG CouponArray

universe w
variable {v : ArrayAction} {H : Decoration} {A B : SpatialAlgebra.Algebra (Rectangles H)}
variable {x y z : MarkedArrays v H} {F : LaxLabels.{w} MarkedDG}

open CouponArray.MarkedContext Index
variable {d e : MarkedContext v H}
variable {X Y : SplitDiagram (RectangleIndex H) MarkedDG}

private lemma eq_projectComponent (d : MarkedContext v H) (k) (h : d.subset = {d.selectedCell k}) :
    ∃ e : d.profile = singleton (d.base.color (d.selectedCell k)),
      𝟙 d.profile ≫ eqToHom e = projectComponent d.profile k := by
  refine HasProjections.proj_unique (proj_id d.profile) (projects_projectComponent d.profile k) ?_
  rw [hasField_projectComponent, live_id]
  refine Set.Subset.antisymm (fun l _ => d.selectedCell_inj ?_) (Set.subset_univ _)
  simpa [h] using d.in_selectedCell l

private lemma eq_letter (d : MarkedContext v H) (i) (h : d.subset = {i}) :
    d.profile = singleton (d.base.color i) := by
  obtain ⟨k, rfl⟩ := d.selectedCell_exists (show i ∈ d.subset by simp [h])
  exact (eq_projectComponent d k h).choose

theorem letter_profile (x : MarkedArrays v H) (i) :
    profile (⟨x, {i}⟩ : MarkedContext v H) = singleton (x.color i) :=
  eq_letter ⟨x, {i}⟩ i rfl

namespace AlgebraIdentification
variable (r : AlgebraIdentification A X)

private lemma singleton_label_eq (d : MarkedContext v H) (i) (h : d.subset = {i})
    (b : SectionLabels X F d.profile)
    (a : A.InputLabels d.base F) (good : ∀ k, r.sectionComponentLabels b k = a (d.selectedCell k)) :
    F.map (eqToHom (congrArg X.obj (eq_letter d i h)) ≫
        (r.singletonIso (d.base.color i)).inv) b.value = a i := by
  obtain ⟨k, rfl⟩ := d.selectedCell_exists (show i ∈ d.subset by simp [h])
  have g (y : RectangleIndex H) (e : d.profile = y) :
      F.map (eqToHom (congrArg X.obj e)) b.value = b.get (𝟙 _ ≫ eqToHom e) := by
    subst y; simp [SectionLabels.value]
  erw [F.map_comp, g _ (eq_letter d _ h), (eq_projectComponent d k h).choose_spec]
  exact good k

def labelDiagram (d : MarkedContext v H) (a : A.InputLabels d.base F) :
    SectionLabels X F d.profile :=
  (r.sectionComponentLabels_bijective d.profile F).2 (fun k => a (d.selectedCell k)) |>.choose

lemma sectionComponentLabels_labelDiagram (d : MarkedContext v H) (a : A.InputLabels d.base F) (k) :
    r.sectionComponentLabels (r.labelDiagram d a) k = a (d.selectedCell k) :=
  congrFun ((r.sectionComponentLabels_bijective d.profile F).2 (fun k => a (d.selectedCell k))).choose_spec k

lemma labelDiagram_go (f : d ⟶ e) (a : A.InputLabels d.base F) :
    (r.labelDiagram d a).push ((MarkedArrays.profileFunctor v H).map f) =
      r.labelDiagram e (A.outputLabels f a) := by
  apply (r.sectionComponentLabels_bijective _ _).1
  funext k
  simp only [r.go, sectionComponentLabels_labelDiagram]
  exact A.outputLabels_component f a k

private abbrev image (v : ArrayAction) (X : SplitDiagram (RectangleIndex H) MarkedDG) :
    SplitDiagram (MarkedContext v H) MarkedDG :=
  (MarkedArrays.tight_profileFunctor v H).pullObj X

private abbrev cellProjection (x : MarkedArrays v H) :=
  (MarkedArrays.cellIndex v H).subsetProbe x

private def factors (x : MarkedArrays v H) : IndexedTensor (fun i => A.cat (x.color i)) where
  diagram := (cellProjection x).subsetDiagram (image v X)
  strong := by
    intro t a b p
    rw [SubsetProbe.apart]
    exact (r.strong.pull (MarkedArrays.tight_profileFunctor v H).toPreservesCuts) _
  singletonIso i := eqToIso (congrArg X.obj (letter_profile x i)) ≪≫ (r.singletonIso _).symm

private def seeded (a : A.InputLabels x F) : F.Input (r.factors x).diagram :=
  (cellProjection x).restrictLabels ((r.labelDiagram (cellProjection x).root a).restrict
      (MarkedArrays.tight_profileFunctor v H).toPreservesCuts)

private lemma seeded_get (a : A.InputLabels x F) (s) :
    (r.seeded a).get s = (r.labelDiagram ⟨x, s⟩ a).value := by
  have m := r.labelDiagram_go
    (d := ⟨x, Set.univ⟩) (SlotSubset.proj _ s (Set.subset_univ _)) a
  erw [Algebra.outputLabels_proj] at m
  erw [← m, SectionLabels.push_value]
  rfl

private lemma input_get (a : A.InputLabels x F) (s) :
    ((r.factors x).input a).get s = (r.labelDiagram ⟨x, s⟩ a).value := by
  have h : (r.factors x).input a = r.seeded a := by
    apply (r.factors x).input_ext
    intro i
    rw [IndexedTensor.input_var]
    change a i = F.map _ ((r.seeded a).get {i})
    rw [seeded_get]
    exact (r.singleton_label_eq ⟨x, {i}⟩ i rfl _ a (r.sectionComponentLabels_labelDiagram ⟨x, {i}⟩ a)).symm
  rw [h, seeded_get]

private def tensorIso (x : MarkedArrays v H) :
    (A.tensorInputs x.color).diagram ≅ (r.factors x).diagram :=
  (A.tensorInputs x.color).iso (r.factors x) (fun _ => Iso.refl _)

private def transfer (d : MarkedContext v H) :
    (A.contextAction v).splitDiagram.obj d ⟶ X.obj d.profile :=
  (r.tensorIso d.base).hom.app d.subset

private lemma transfer_eval (d : MarkedContext v H) (a : A.InputLabels d.base F) :
    F.map (r.transfer d) (((A.tensorInputs _).input a).get d.subset) =
      (r.labelDiagram d a).value := by
  change (((A.tensorInputs _).input a).push (r.tensorIso _).hom).get d.subset = _
  rw [tensorIso, IndexedTensor.iso_hom, IndexedTensor.push_map]
  simp only [Iso.refl_hom, F.map_id, IndexedTensor.input_var]
  exact r.input_get ..

private instance (d : MarkedContext v H) : IsIso (r.transfer d) :=
  ⟨⟨(r.tensorIso d.base).inv.app d.subset,
    congrArg (fun f => f.app d.subset) (r.tensorIso d.base).hom_inv_id,
    congrArg (fun f => f.app d.subset) (r.tensorIso d.base).inv_hom_id⟩⟩

private def comparison (v : ArrayAction) : (A.contextAction v).splitDiagram ⟶ image v X where
  app := r.transfer
  natural {d e f} h := by
    apply SubsetDiagram.ext_eval (R := (A.tensorInputs d.base.color).diagram) (s := d.subset)
    intro F a
    rw [← (A.tensorInputs _).input_eta a]
    erw [F.map_comp, F.map_comp (r.transfer d), A.contextAction_map,
      transfer_eval, transfer_eval, ← labelDiagram_go, SectionLabels.push_value]
    exact (SectionLabels.active_value _ ((MarkedArrays.tight_profileFunctor v H).active h)).symm
  unit := by
    rintro ⟨x, s⟩ h
    obtain rfl : s = ∅ := (SlotSubset.blank_iff _).mp h
    exact (r.tensorIso x).hom.unit
  split := by
    rintro ⟨x, s⟩ _ _ _ _ c
    cases c.fst
    cases c.snd
    have h := (r.tensorIso x).hom.decompose ((MarkedArrays.cellIndex v H).disjointUnion c)
    have e := (cellProjection x).apart (image v X) ((MarkedArrays.cellIndex v H).disjointUnion c)
    erw [e] at h
    exact h

private instance (v : ArrayAction) : IsIso (r.comparison v) := by
  have : ∀ d, IsIso ((r.comparison v).app d) :=
    fun d => inferInstanceAs (IsIso (r.transfer d))
  exact SplitDiagram.iso_of_iso_apps _

def contextActionIso (v : ArrayAction) :
    (A.contextAction v).splitDiagram ≅ (MarkedArrays.tight_profileFunctor v H).pullObj X :=
  asIso (r.comparison v)

lemma contextAction_eval (d : MarkedContext v H) (a : A.InputLabels d.base F) :
    F.map ((r.contextActionIso v).hom.app d) (((A.tensorInputs _).input a).get d.subset) =
      (r.labelDiagram d a).value :=
  r.transfer_eval d a

variable (s : AlgebraIdentification B Y) (m : A ⟶ B) (g : X ⟶ Y)
  (sq : ∀ {P : Topology.Prism} (c : Color (Rectangles H) P),
    m.app c ≫ (s.singletonIso c).hom = (r.singletonIso c).hom ≫ g.app (singleton c))

include sq

lemma labelDiagram_post (d : MarkedContext v H) (a : A.InputLabels d.base F) :
    (r.labelDiagram d a).post g =
      s.labelDiagram d (fun i => F.map (m.app _) (a i)) := by
  apply (s.sectionComponentLabels_bijective _ _).1
  funext k
  apply F.map_injective (s.singletonIso _).hom
  erw [s.singletonIso_sectionComponentLabels, SectionLabels.post_get, ← r.singletonIso_sectionComponentLabels,
    sectionComponentLabels_labelDiagram, sectionComponentLabels_labelDiagram, ← F.map_comp, ← F.map_comp, sq]
  rfl

@[reassoc]
lemma contextAction_natural (v : ArrayAction) :
    (m.contextAction v).splitDiagram ≫ (s.contextActionIso v).hom =
      (r.contextActionIso v).hom ≫ ((MarkedArrays.tight_profileFunctor v H).pull MarkedDG).map
        g := by
  apply SplitDiagram.Hom.ext
  funext d
  rw [SplitDiagram.comp_app, SplitDiagram.comp_app]
  apply SubsetDiagram.ext_eval (R := (A.tensorInputs d.base.color).diagram) (s := d.subset)
  intro F a
  rw [← (A.tensorInputs _).input_eta a]
  erw [F.map_comp, F.map_comp ((r.contextActionIso v).hom.app d),
    Algebra.Hom.contextAction_app, contextAction_eval, contextAction_eval, ← labelDiagram_post r s m g sq]
  rfl

end AlgebraIdentification

namespace IsLocal
variable {F G : SpatialAlgebra.Diagram (Rectangles H)} (s : IsLocal F) (t : IsLocal G)

def contextActionIso (v : ArrayAction) :
    (s.algebra.contextAction v).splitDiagram ≅ (MarkedArrays.tight_profileFunctor v H).pullObj
      (namedDiagram F) :=
  s.algebraIdentification.contextActionIso v

@[reassoc]
lemma contextAction_natural (v : ArrayAction) (k : F ⟶ G) :
    ((s.algebraMap t k).contextAction v).splitDiagram ≫ (t.contextActionIso v).hom =
      (s.contextActionIso v).hom ≫ ((MarkedArrays.tight_profileFunctor v H).pull MarkedDG).map
        (reflectMap k) :=
  s.algebraIdentification.contextAction_natural _ _ _ (singletonIso_map k) v

end IsLocal

end

end OAI.Geometry.Skein.SpatialAlgebra
