import OAI.CategoryTheory.DG.NullarySlices
import OAI.CategoryTheory.DG.PrismWeights
import OAI.CategoryTheory.DG.RestrictionEquivalence
import OAI.CategoryTheory.DG.SplitCofibrations
import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.CategoryTheory.DG.StringDescent

/-!
Fiberwise asphericity controls the unit of the Kan extension used to transport Segal diagrams.
-/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

/-! A vertical form of the string test. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.Grothendieck

universe v u

variable {H V : Type} [SmallCategory H] [SmallCategory V]
  {B : H × V → Type} [∀ i, SmallCategory (B i)] {D : H → Type} [∀ h, SmallCategory (D h)]
  {s : IndexedCat B} {t : IndexedCat D}
  {C : Type u} [Category.{v} C] [Relative C]

namespace KanExtension

open _root_.CategoryTheory.Prod

abbrev PointCategory := Discrete Unit

section
variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {T : J → Type} [∀ j, SmallCategory (T j)] (r : IndexedCat T) (l : I ⥤ J)

def flank : IndexedCat (fun i => T (l.obj i)) where
  act f := r.act (l.map f)
  id_act _ := by simp
  comp_act _ _ := by simp

def identity : (flank r l).Change r l where
  fiberMap _ := 𝟭 _
  match_act _ := rfl

instance [l.Faithful] : (identity r l).totalMap.Faithful := by
  refine ⟨fun {x y} f g e => ?_⟩
  rcases f with ⟨a, m⟩; rcases g with ⟨b, n⟩
  obtain rfl : a = b := l.map_injective (congrArg Hom.base e)
  congr
  exact (by
    have e' := Grothendieck.fiber_of_eq e
    erw [eqToHom_refl, id_comp] at e'
    exact e')

lemma identity_present {x y : Grothendieck (flank r l)}
    (f : (identity r l).totalMap.obj x ⟶ (identity r l).totalMap.obj y)

    (a : x.base ⟶ y.base) (e : f.base = l.map a) :
    ∃ g, (identity r l).totalMap.map g = f := by
  rcases f with ⟨b, n⟩
  change b = _ at e
  subst b
  exact ⟨⟨a, n⟩, rfl⟩

end

abbrev src (s : IndexedCat B) (h : H) := identity s (sectR h V)

abbrev columnFoot (h : H) := (Functor.const PointCategory).obj h

instance (h : H) : (columnFoot h).Faithful where
  map_injective _ := Subsingleton.elim _ _

abbrev tgt (t : IndexedCat D) (h : H) := identity t (columnFoot h)

def col (c : s.Change t (fst H V)) (h : H) :
    (flank s (sectR h V)).Change (flank t (columnFoot h)) ((Functor.const V).obj
        (Discrete.mk ())) where
  fiberMap v := c.fiberMap (h, v)
  match_act a := c.match_act ((sectR h V).map a)

variable (c : s.Change t (fst H V)) (h : H)

def square :
    (src s h).totalMap ⋙ c.totalMap ⟶ (col c h).totalMap ⋙ (tgt t h).totalMap :=
  𝟙 _

def squareComma (y : Grothendieck (flank t (columnFoot h))) :=
  CostructuredArrow.map₂ (KanExtension.square c h) (𝟙 ((tgt t h).totalMap.obj y))

lemma squareHom {y : Grothendieck (flank t (columnFoot h))}
    (x : CostructuredArrow (col c h).totalMap y) :
    ((squareComma c h y).obj x).hom = (tgt t h).totalMap.map x.hom := by
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [id_comp, comp_id]; rfl

instance squareAdj (y : Grothendieck (flank t (columnFoot h))) :
    (squareComma c h y).IsRightAdjoint := by
  have : (sectR h V).Faithful := ⟨fun e => congrArg (fun f => f.2) e⟩
  apply rightAdjointOfUnit
  intro z
  let a : z.left.base ⟶ (h, z.left.base.2) := z.hom.base ×ₘ 𝟙 _
  let x : Grothendieck (flank s (sectR h V)) := ⟨_, (s.act a).obj z.left.fiber⟩
  let p : z.left ⟶ (src s h).totalMap.obj x := lift s a _
  have hp : Cocart (projection s) p := lift_cocart ..
  have hq := cocart_move c p hp
  obtain ⟨g, w, b⟩ := hq.exists_lift z.hom (𝟙 h) (comp_id _)
  obtain ⟨g, rfl⟩ := identity_present t (columnFoot h)
    (x := (col c h).totalMap.obj x) (y := y) g (Discrete.eqToHom (Subsingleton.elim _ _)) b
  refine ⟨CostructuredArrow.mk g, CostructuredArrow.homMk p ?_, fun r => ?_⟩
  · rw [squareHom]; exact w
  constructor
  · intro u v e
    have e' : p ≫ (src s h).totalMap.map u.left = p ≫ (src s h).totalMap.map v.left :=
      congrArg CommaMorphism.left e
    refine CostructuredArrow.hom_ext _ _ ((src s h).totalMap.map_injective (hp.ext e' ?_))
    refine Prod.hom_ext rfl ?_
    exact (id_comp _).symm.trans
      ((congrArg (fun f => f.base.2) e').trans (id_comp _))
  intro u
  have uw := CostructuredArrow.w u
  rw [squareHom] at uw
  let k := u.left.base.2
  obtain ⟨f, e, l⟩ := hp.exists_lift u.left ((sectR h V).map k) (by

    refine Prod.hom_ext ?_ (id_comp _)
    exact (comp_id _).trans (((congrArg Hom.base uw).symm).trans (comp_id _)))
  obtain ⟨f, rfl⟩ := identity_present s (sectR h V) (y := r.left) f k l
  refine ⟨CostructuredArrow.homMk f ?_, CostructuredArrow.hom_ext _ _ e⟩
  apply (tgt t h).totalMap.map_injective
  refine hq.ext ?_ rfl
  rw [Functor.map_comp]
  change _ ≫ c.totalMap.map ((src s h).totalMap.map f) ≫ _ = _
  rw [← assoc, ← Functor.map_comp, e]
  exact uw.trans w.symm

variable {c}

def Test (c : s.Change t (fst H V)) : Prop :=
  ∀ h : H, (col c h).StringEquivalences

lemma trivialStep {A : PointCategory → Type} [∀ i, SmallCategory (A i)] {r : IndexedCat A}
    (X : Grothendieck r ⥤ C) : InvertsCocart X := by
  intro i j a x
  obtain rfl : i = j := by cases i; cases j; rfl
  obtain rfl : a = 𝟙 i := Subsingleton.elim _ _
  have : IsIso (lift r (𝟙 i) x) := by
    obtain ⟨g, eg⟩ := fiberInclusion_surj (lift r (𝟙 i) x) rfl
    rw [← eg]
    have hx := cocart_lift r (𝟙 i) x
    rw [← eg] at hx
    have hx := (mem_cocart_iff _).mp hx
    rw [fiberInclusion_fiber] at hx
    have := @IsIso.of_isIso_comp_left _ _ _ _ _ _ g _ hx
    exact (iso_fiberInclusion_iff ..).mpr this
  exact WeakEq.iso _

open OAI.CategoryTheory.DG.PrismAction

variable [PointwiseConservative C] [ExtendsLeft C] [Saturated C] [HasLocalPresheafModels C]

lemma Test.iso (hc : Test c) {X : Grothendieck s ⥤ C} {Y : Grothendieck t ⥤ C}
    {f : DerivedHom X (c.totalMap ⋙ Y)} (hl : IsLan c.totalMap f) (hx : InvertsCocart X) :
      IsIso f := by
  apply PointwiseConservative.pointwise
  rintro ⟨⟨h, v⟩, x⟩
  change IsIso (hoEval ((src s h).totalMap.obj ⟨v, x⟩) f)
  rw [← hoEval_res]
  suffices m : IsIso (res (src s h).totalMap f) by infer_instance
  have g : (trivialAction _).LocalSpaceEquiv (cocart _) (col c h).totalMap :=
    (hc h).localDiagramEquiv.retarget _ (fun _ => iff_of_true (trivialStep _).inverts (isLocal_trivialAction _).inverts)
  have l : IsLan (col c h).totalMap (Y := (tgt t h).totalMap ⋙ Y)
      (res (src s h).totalMap f ≫ ho (whiskerRight (KanExtension.square c h) Y)) :=
    (hl.square_iff _ _ _ _).mpr (fun y =>
      PreservesHocolim.of_adjunction (Adjunction.ofIsRightAdjoint (squareComma c h y)) _)
  have e : whiskerRight (KanExtension.square c h) Y = 𝟙 _ := whiskerRight_id Y
  erw [e, ho_id, comp_id] at l
  exact (g.transfer (compatibleJoin_trivialAction _)).isIso (hx.res _).inverts
    (l.marked (isLocal_trivialAction _).inverts)

end KanExtension

namespace KanExtension
open _root_.CategoryTheory.Prod

structure Contraction (F : V ⥤ Type) where
  hub : V
  apex : F.obj hub
  corner : V ⥤ V
  endface : V ⥤ V
  zero : corner ⟶ 𝟭 _
  one : corner ⟶ endface
  fromHub : (Functor.const V).obj hub ⟶ endface
  inclusion : F ⟶ corner ⋙ F
  start (v : V) (x : F.obj v) : F.map (zero.app v) (inclusion.app v x) = x
  finish (v : V) (x : F.obj v) :
    F.map (one.app v) (inclusion.app v x) = F.map (fromHub.app v) apex

namespace Contraction
variable {F : V ⥤ Type} (s : Contraction F)

def wall : F.Elements ⥤ F.Elements where
  obj x := ⟨F.map (s.fromHub.app x.1) s.apex⟩
  map f := ⟨s.endface.map f.1, by
    rw [← Functor.map_comp_apply, ← s.fromHub.naturality]
    erw [id_comp]
    rfl⟩
  map_id _ := Functor.Elements.Hom.ext (s.endface.map_id _)
  map_comp _ _ := Functor.Elements.Hom.ext (s.endface.map_comp _ _)

def z : mapElements s.corner s.inclusion ⟶ 𝟭 _ where
  app _ := ⟨_, s.start _ _⟩
  naturality _ _ _ := Functor.Elements.Hom.ext (s.zero.naturality _)

def u : mapElements s.corner s.inclusion ⟶ s.wall where
  app _ := ⟨_, s.finish _ _⟩
  naturality _ _ _ := Functor.Elements.Hom.ext (s.one.naturality _)

def p : (Functor.const _).obj (F.elementsMk s.hub s.apex) ⟶ s.wall where
  app x := ⟨s.fromHub.app x.1, rfl⟩

  naturality _ _ _ := Functor.Elements.Hom.ext (s.fromHub.naturality _)

lemma aspheric (s : Contraction F) : Aspheric F.Elements :=
  Aspheric.zigzag ((Zigzag.of_hom s.z).symm.trans
    ((Zigzag.of_hom s.u).trans (Zigzag.of_hom s.p).symm))

end Contraction

abbrev doneMap (V : Type) [SmallCategory V] := (Functor.const V).obj (Discrete.mk ())

section
variable {X : V ⥤ Type} {Y : PointCategory ⥤ Type} (f : X ⟶ doneMap V ⋙ Y)
  (y : Y.obj (.mk ()))

def fiber : V ⥤ Type where
  obj v := {x : X.obj v // f.app v x = y}
  map a := ↾(fun x => ⟨X.map a x.1, by
    have h := NatTrans.naturality_apply f a x.1
    rw [h]
    change Y.map (𝟙 _) _ = _
    rw [Y.map_id]
    exact x.2⟩)
  map_id _ := by ext; exact congr($(X.map_id _) _)
  map_comp _ _ := by ext; exact congr($(X.map_comp _ _) _)

def tubeChart :
    (fiber f y).Elements ⥤ StructuredArrow (D := Y.Elements) (Y.elementsMk (.mk ()) y : Y.Elements)
      (mapElements _ f) where
  obj x := StructuredArrow.mk (C := X.Elements) (Y := X.elementsMk x.1 x.2.1)
    ⟨𝟙 _, by
      rw [Y.map_id]
      exact x.2.2.symm⟩
  map g := StructuredArrow.homMk ⟨g.1, congrArg Subtype.val g.2⟩
    (Functor.Elements.Hom.ext (Subsingleton.elim _ _))
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

instance : (tubeChart f y).IsEquivalence where
  faithful := ⟨fun e => Functor.Elements.Hom.ext (congrArg (fun g => g.right.1) e)⟩
  full := ⟨fun g => ⟨⟨g.right.1, Subtype.ext g.right.2⟩, StructuredArrow.hom_ext _ _ rfl⟩⟩
  essSurj := ⟨fun z => by
    have eq : f.app z.right.1 z.right.2 = y := by
      have e := z.hom.2
      rw [show z.hom.1 = 𝟙 _ from Subsingleton.elim _ _, Y.map_id] at e
      exact e.symm
    exact ⟨(fiber f y).elementsMk z.right.1 ⟨z.right.2, eq⟩, ⟨StructuredArrow.isoMk (Iso.refl _)
      (Functor.Elements.Hom.ext (Subsingleton.elim _ _))⟩⟩⟩

lemma realize (h : ∀ y, Aspheric (fiber f y).Elements) : DiscreteHocolimEquiv _ f := by
  apply DiscreteHocolimEquiv.of_homotopyFinal
  rintro @⟨⟨⟨⟩⟩, y⟩
  exact (aspheric_iff_of_equivalence (tubeChart f y).asEquivalence).mp (h y)

end

abbrev fiberAt (c : s.Change t (fst H V)) (h : H)
    {n : ℕ} (y : EdgeString (D h) n) :=
  fiber ((col c h).strings n) y

lemma realizeTest {c : s.Change t (fst H V)}
    (hyp : ∀ (h : H) (n : ℕ) (y : EdgeString (D h) n),
      Nonempty (Contraction (KanExtension.fiberAt c h y))) : Test c :=
  fun h n => realize _ (fun y => (hyp h n y).some.aspheric)

end KanExtension

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.Grothendieck
open Function (Surjective)

universe v u

variable {H V : Type} [SmallCategory H] [SmallCategory V]
  {B : H × V → Type} [∀ i, SmallCategory (B i)] {D : H → Type} [∀ h, SmallCategory (D h)]
  {s : IndexedCat B} {t : IndexedCat D}
  {C : Type u} [Category.{v} C] [Relative C]

namespace KanExtension

variable [PointwiseConservative C] [ExtendsLeft C] [Saturated C] [HasLocalPresheafModels C]

def InvertibleLanUnit {I K : Type} [SmallCategory I] [SmallCategory K] (u : I ⥤ K) (X : I ⥤ C) :
    Prop :=
  ∀ ⦃Y : K ⥤ C⦄ ⦃f : DerivedHom X (u ⋙ Y)⦄, IsLan u f → IsIso f

section
variable {I K L : Type} [SmallCategory I] [SmallCategory K] [SmallCategory L]
  {u : I ⥤ K} {v : K ⥤ L}

omit [Saturated C] [HasLocalPresheafModels C] in
lemma InvertibleLanUnit.after [v.Full] [v.Faithful] {X : I ⥤ C} (h : InvertibleLanUnit u X) :
    InvertibleLanUnit (u ⋙ v) X := by
  intro Z f hf
  obtain ⟨Y, g, hg⟩ := lan_exists u X
  change DerivedHom X (u ⋙ v ⋙ Z) at f
  obtain ⟨p, rfl⟩ := hg.exists_desc f
  have := h hg
  have := ((hg.then_iff v p).mp hf).iso_ff
  infer_instance

omit [Saturated C] [HasLocalPresheafModels C] in
lemma InvertibleLanUnit.discard [u.Full] [u.Faithful] (hu : Surjective u.obj)
    {Y : K ⥤ C} (h : InvertibleLanUnit (u ⋙ v) (u ⋙ Y)) : InvertibleLanUnit v Y := by
  intro Z p hp
  have g : IsLan u (Y := Y) (𝟙 _) := by
    rw [isLan_iff]
    intro k
    obtain ⟨i, rfl⟩ := hu k

    exact (leftAt_ff_iff _ _ _).mpr (by infer_instance)
  have e := h (IsLan.trans g hp)
  rw [id_comp] at e
  apply PointwiseConservative.pointwise
  intro k
  obtain ⟨i, rfl⟩ := hu k
  rw [← hoEval_res]; infer_instance

end

open _root_.CategoryTheory.Prod

lemma envInvertibleLanUnit [∀ i, HasProjections (B i)] [∀ h, HasProjections (D h)]
    [s.StrictTransport] [t.StrictTransport]
    {c : s.Change t (fst H V)} {k : PreservesCuts c.totalMap} {p : ∀ i,
        PreservesCuts (c.fiberMap i)}
    (test : Test (c.activeCat p)) {X : ActiveCat (Grothendieck s) ⥤ C} (hx : ActiveLocal X) :
    InvertibleLanUnit k.activeCat X := by
  let : (activeToTotal s).IsEquivalence := (activeToTotalEquiv s).isEquivalence_functor
  let : (activeToTotal t).IsEquivalence := (activeToTotalEquiv t).isEquivalence_functor
  refine InvertibleLanUnit.discard (v := k.activeCat) (C := C) (Y := X) (u := activeToTotal s)
    (fun x => ⟨_, show
    (activeToTotal s).obj ((totalToActive s).obj x) = x from rfl⟩) ?_
  rw [← activeToTotal_change c p k]
  exact InvertibleLanUnit.after (fun _ _ hf => test.iso hf ((activeLocal_iff _).mp hx))

end KanExtension

variable [MonoidalCategory C] [SymmetricCategory C]

section
universe a b r q
variable {I K : Type} [SmallCategory I] [SmallCategory K]
  {A : I → Type a} [∀ i, SubstitutionSystem.{r} (A i)] [IndexedSubstitution A]
  {E : K → Type b} [∀ k, SubstitutionSystem.{q} (E k)] [IndexedSubstitution E]
  {F : I ⥤ K} (p : IndexedSubstitution.Map A E F)

lemma active_step {i j : I} (f : i ⟶ j) (x : TermContext (A i)) :
    Active (lift (IndexedSubstitution.indexedCat A) f x) := (TotalContext.active_iff ..).mpr
      (Active.id _)

structure SegalTransport (X : SplitDiagram (TotalContext A) C) : Prop where
  segal : X.Segal
  steps : ∀ {i j : I} (f : i ⟶ j) (x : TermContext (A i)), WeakEq (X.map (active_step f x))

lemma we_iff_base_step {x y : TotalContext A} (X : SplitDiagram (TotalContext A) C) (f : x ⟶ y)
    (a : Active f)
    (iso : IsIso f.fiber) :
    WeakEq (X.map a) ↔ WeakEq (X.map (active_step f.base x.fiber)) := by
  have b :=
    (strictOnSlots_fiberInclusion (IndexedSubstitution.indexedCat A) _).preservesSlots.active
      (f := f.fiber) a
  rw [show X.map a = X.map (active_step f.base x.fiber) ≫ X.map b from by
    rw [← X.map_comp]
    congr 1
    exact (factor _ f).symm]
  have : IsIso ((fiberInclusion (IndexedSubstitution.indexedCat A) y.base).map f.fiber) :=
    ((fiberInclusion (IndexedSubstitution.indexedCat A) y.base).mapIso (asIso f.fiber)).isIso_hom
  have := X.map_iso b
  exact (WeakEq.iso _).left

lemma stepWe (Y : SplitDiagram (TotalContext E) C) {i j : I} (f : i ⟶ j) (x : TermContext (A i)) :
    WeakEq ((p.strictOnSlots.preservesSlots.pullObj Y).map (active_step f x)) ↔
      WeakEq (Y.map (active_step (F.map f) ((p.change.fiberMap i).obj x))) := by
  refine we_iff_base_step Y (p.change.totalMap.map _) (p.strictOnSlots.preservesSlots.active
      (active_step f x)) ?_

  erw [IndexedCat.Change.totalMap_fiber, lift_fiber, CategoryTheory.Functor.map_id]
  infer_instance

lemma SegalTransport.pull {Y : SplitDiagram (TotalContext E) C} (h : SegalTransport Y) :
    SegalTransport (p.strictOnSlots.preservesSlots.pullObj Y) :=
  ⟨h.segal.pull _, fun f x => (stepWe p Y f x).mpr (h.steps ..)⟩

lemma segalTransport_iff [RelativeTensor C] {X Y : SplitDiagram (TotalContext A) C} {f : X ⟶ Y}
    (w : WeakEq f) :
    SegalTransport X ↔ SegalTransport Y := by
  have s {i j : I} (g : i ⟶ j) (x : TermContext (A i)) :
      WeakEq (X.map (active_step g x)) ↔ WeakEq (Y.map (active_step g x)) := by
    rw [← (w _).left, f.natural]
    exact (w _).right
  have h := SplitDiagram.segalBelow_iff_weakEq w (fun _ => True)
  exact ⟨fun k => ⟨(h.mp (k.segal.below _)).segal, fun _ _ => (s ..).mp (k.steps ..)⟩,
    fun k => ⟨(h.mpr (k.segal.below _)).segal, fun _ _ => (s ..).mpr (k.steps ..)⟩⟩

end

open _root_.CategoryTheory.Prod KanExtension

variable {A : H × V → Type} [∀ i, SubstitutionSystem.{0} (A i)] [IndexedSubstitution A]
  {E : H → Type} [∀ h, SubstitutionSystem.{0} (E h)] [IndexedSubstitution E]
  (p : IndexedSubstitution.Map A E (fst H V))

abbrev substEnv :=
  p.change.activeCat (fun i => (p.map i).strictOnSlots.preservesSlots.toPreservesCuts)

structure FiberwiseAspherical : Prop where
  base : Aspheric V
  ridges (h : H) {n : ℕ} (y : EdgeString (ActiveCat (TermContext (E h))) n) :
    Nonempty (Contraction (KanExtension.fiberAt (substEnv p) h y))

namespace FiberwiseAspherical
variable {p} (k : FiberwiseAspherical p)
include k

lemma exists_presentation (h : H) (x : TermContext (E h)) :
    ∃ (v : V) (a : TermContext (A (h, v))), (p.change.fiberMap _).obj a = x := by
  let y : EdgeString (ActiveCat (TermContext (E h))) 0 := ⟨fun _ => ⟨x⟩, fun i => i.elim0⟩
  obtain ⟨s⟩ := k.ridges h y
  exact ⟨s.hub, (s.apex.1.obj 0).underlying, congrArg (fun y => (y.obj 0).underlying) s.apex.2⟩

lemma surj : Surjective p.totalMap.obj := by
  rintro ⟨h, x⟩
  obtain ⟨v, a, rfl⟩ := k.exists_presentation h x
  exact ⟨⟨_, a⟩, rfl⟩

lemma ess : p.totalMap.EssSurj :=
  ⟨fun y => by obtain ⟨x, rfl⟩ := k.surj y; exact ⟨x, ⟨Iso.refl _⟩⟩⟩

lemma detects (Y : SplitDiagram (TotalContext E) C) :
    SegalTransport (p.strictOnSlots.preservesSlots.pullObj Y) ↔ SegalTransport Y := by
  have := k.ess
  refine ⟨fun h => ⟨(p.strictOnSlots.preservesSlots.segal_pull_iff _).mp h.segal, ?_⟩,
      fun h => h.pull p⟩
  intro i j f x
  obtain ⟨v, a, rfl⟩ := k.exists_presentation i x
  exact (stepWe p Y (f ×ₘ 𝟙 v) a).mp (h.steps ..)

lemma we {X Y : SplitDiagram (TotalContext E) C} (f : X ⟶ Y) :
    WeakEq ((p.strictOnSlots.preservesSlots.pull C).map f) ↔ WeakEq f := by
  have := k.ess
  exact p.strictOnSlots.preservesSlots.toPreservesCuts.weakEq_pull_iff f

open Limits

variable [HasColimitsOfSize.{0, 0} C] [HasCofFactorization C] [CofCategory C] [LeftProper C]
  [CofibrantUnit C]
  [HasLocalPresheafModels C]

lemma unit {X : SplitDiagram (TotalContext A) C} (hn : X.UnderlyingCofibrant)
    (hx : SegalTransport X) :
    WeakEq ((p.strictOnSlots.preservesSlots.splitExtensionAdj C).unit.app X) := by
  have test : Test (substEnv p) := realizeTest (fun h _ => k.ridges h)
  have mild : p.strictOnSlots.preservesSlots.InitialLan C :=
    AsphericNullary.initialLan (TotalContext.asphericNullary _) (TotalContext.asphericNullary _)
    (p.nullaryInitial_iff.mpr (AsphericCover.fst H k.base).homotopyInitial)
  have rose : InvertibleLanUnit p.strictOnSlots.preservesSlots.activeCat X.activeCat :=
    envInvertibleLanUnit (X := X.activeCat) (k := p.strictOnSlots.preservesSlots.toPreservesCuts) test (fun _ _ f x => hx.steps f x)
  have e := rose (hn.isLan p.strictOnSlots.preservesSlots mild)
  rw [PreservesCuts.underlyingMap_ho] at e
  have w := (Saturated.weakEq_iff _).mpr e
  exact fun x => w ⟨x⟩

end FiberwiseAspherical

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
