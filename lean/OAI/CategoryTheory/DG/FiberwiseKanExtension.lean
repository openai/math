import OAI.CategoryTheory.DG.CocartesianTransport
import OAI.CategoryTheory.DG.ParameterizedKan

/-!
Kan extensions along the projection and along a change of fibers are computed by colimits and Kan
extensions in the fibers.
-/

/-! ## `Grothendieck` Kan extensions -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open Limits

variable {I : Type} [SmallCategory I]
  {B : I → Type} [∀ i, SmallCategory (B i)]
  {D : I → Type} [∀ i, SmallCategory (D i)]
  {s : IndexedCat B} {t : IndexedCat D}
  {C : Type u} [Category.{v} C] [Relative C]

lemma rightAdjointOfUnit {A : Type*} {Z : Type*} [Category* A] [Category* Z]
    (F : A ⥤ Z)
    (h : ∀ z : Z, ∃ (a : A) (e : z ⟶ F.obj a), ∀ b : A,
      Function.Bijective (fun f : a ⟶ b => e ≫ F.map f)) :
    F.IsRightAdjoint := by
  choose a e he using h
  refine (Adjunction.adjunctionOfEquivLeft
    (fun z b => Equiv.ofBijective _ (he z b)) ?_).isRightAdjoint
  intro z b b' f g
  change e z ≫ F.map _ = (e z ≫ _) ≫ _
  rw [assoc, F.map_comp]

namespace Grothendieck

variable (s)

lemma canonicalMap_bij_res (x : Grothendieck s) {i : I} (a : x.base ⟶ i) (y : B i) :
    Function.Injective (fun f : (push x a).fiber ⟶ y =>
      canonicalMap x a ≫ (fiberInclusion s i).map f) ∧
    ∀ g : x ⟶ (fiberInclusion s i).obj y, g.base = a →
      ∃ f, canonicalMap x a ≫ (fiberInclusion s i).map f = g := by
  have h := lift_cocart s a x.fiber
  refine ⟨fun _ _ e => fiberInclusion_inj (h.ext e rfl), ?_⟩
  intro g eg
  obtain ⟨f, hf, ef⟩ := h.exists_lift g (𝟙 i) ((comp_id _).trans eg.symm)
  obtain ⟨k, rfl⟩ := fiberInclusion_surj f ef
  exact ⟨k, hf⟩

def fiberToComma (i : I) : B i ⥤ CostructuredArrow (projection s) i where
  obj y := CostructuredArrow.mk (Y := (fiberInclusion s i).obj y) (𝟙 i)
  map f := CostructuredArrow.homMk ((fiberInclusion s i).map f) (id_comp _)
  map_id _ := CostructuredArrow.hom_ext _ _ ((fiberInclusion s i).map_id _)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ ((fiberInclusion s i).map_comp _ _)

instance (i : I) : (fiberToComma s i).IsRightAdjoint := by
  apply rightAdjointOfUnit
  intro z
  refine ⟨(push z.left z.hom).fiber, CostructuredArrow.homMk (canonicalMap z.left z.hom)
      (comp_id _),
    fun b => ?_⟩
  obtain ⟨inj, surj⟩ := canonicalMap_bij_res s z.left z.hom b
  constructor
  · intro f g e
    exact inj (congrArg (fun h => h.left) e)
  · intro g
    have eg := CostructuredArrow.w g
    change g.left.base ≫ 𝟙 i = z.hom at eg
    erw [comp_id] at eg
    obtain ⟨f, hf⟩ := surj _ eg
    exact ⟨f, CostructuredArrow.hom_ext _ _ hf⟩

variable {s}

omit [Relative C] in
def fiberInclusionConst (s : IndexedCat B) (Y : I ⥤ C) (i : I) :
    fiberInclusion s i ⋙ projection s ⋙ Y ⟶ (const _).obj (Y.obj i) where
  app _ := 𝟙 _
  naturality _ _ g := by
    change Y.map (𝟙 i) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [Y.map_id]

def fiberInclusionCocone {A : Grothendieck s ⥤ C} {Y : I ⥤ C}
    (f : DerivedHom A (projection s ⋙ Y)) (i : I) :
    DerivedHom (fiberInclusion s i ⋙ A) ((const _).obj (Y.obj i)) :=
  res (fiberInclusion s i) f ≫ ho (fiberInclusionConst s Y i)

lemma fiberInclusionCocone_eq {A : Grothendieck s ⥤ C} {Y : I ⥤ C}
    (f : DerivedHom A (projection s ⋙ Y)) (i : I) :
    fiberInclusionCocone f i = res (fiberToComma s i) (leftAt _ f i) := by
  rw [fiberInclusionCocone, leftAt, HoAction.comp, ← res_comp, res_ho]
  congr 2
  exact NatTrans.ext (funext fun _ => (Y.map_id i).symm)

def liftNat {i j : I} (a : i ⟶ j) : fiberInclusion s i ⟶ s.act a ⋙ fiberInclusion s j where
  app := lift s a
  naturality _ _ := lift_nat s a

variable {A : Grothendieck s ⥤ C} {Y : I ⥤ C}

lemma fiberInclusionCocone_naturality (f : DerivedHom A (projection s ⋙ Y))
    {i j : I} (a : i ⟶ j) :
    fiberInclusionCocone f i ≫ hoConst (B i) (ho (Y.map a)) =
      ho (whiskerRight (liftNat a) A) ≫ res (s.act a) (fiberInclusionCocone f j) := by
  rw [fiberInclusionCocone, fiberInclusionCocone, assoc, hoConst_ho, HoAction.comp, ← res_comp,
      res_ho]
  erw [← res_natural_assoc, ← ho_comp, ← ho_comp]
  congr 2
  exact NatTrans.ext (funext fun _ => (id_comp _).trans (comp_id _).symm)

lemma iso_fiberwise [PointwiseConservative C] {A' : Grothendieck s ⥤ C} (f : DerivedHom A A') :
    IsIso f ↔ ∀ i, IsIso (res (fiberInclusion s i) f) := by
  refine ⟨fun _ _ => inferInstance, fun h => PointwiseConservative.pointwise f (fun x => ?_)⟩
  change IsIso (hoEval ((fiberInclusion s x.base).obj x.fiber) f)
  rw [← hoEval_res]
  infer_instance

variable [ExtendsLeft C] [PointwiseConservative C]

lemma lan_iff (f : DerivedHom A (projection s ⋙ Y)) :
    IsLan (projection s) f ↔ ∀ i, IsHocolim (fiberInclusionCocone f i) := by
  rw [isLan_iff]
  refine forall_congr' fun i => ?_
  rw [fiberInclusionCocone_eq]
  exact ((PreservesHocolim.of_adjunction (Adjunction.ofIsRightAdjoint (fiberToComma s i))
        _).cocone_iff _).symm

lemma map_iso_iff {f : DerivedHom A (projection s ⋙ Y)} (hf : IsLan (projection s) f)
    {i j : I} (a : i ⟶ j) :
    IsIso (ho (Y.map a)) ↔
      HocolimEquiv (s.act a) (Y := fiberInclusion s j ⋙ A) (ho (whiskerRight (liftNat a) A)) := by
  replace hf := (lan_iff _).mp hf
  erw [HocolimEquiv.test _ _ (hf j), HocolimEquiv.pull, ← fiberInclusionCocone_naturality]
  exact ((hf i).post_iff _).symm

end Grothendieck

namespace IndexedCat.Change

open Grothendieck

/-! ## Comparison with the fibers -/

section
variable {J : Type} [SmallCategory J]
  {E : J → Type} [∀ j, SmallCategory (E j)]
  {v : IndexedCat E} {F : I ⥤ J}
  (c : s.Change v F)

lemma map_fiber' (i : I) {b b' : B i} (f : b ⟶ b') :
    c.totalMap.map ((fiberInclusion s i).map f) =
      (fiberInclusion v _).map ((c.fiberMap i).map f) := by
  have := cast_map (c.totalMap_fiberInclusion i) f
  erw [eqToHom_refl, eqToHom_refl, id_comp, comp_id] at this
  exact this

variable {X : Grothendieck s ⥤ C} {Y : Grothendieck v ⥤ C}

def fiberIso (c : s.Change v F) (Y : Grothendieck v ⥤ C) (i : I) :
    fiberInclusion s i ⋙ c.totalMap ⋙ Y ≅ c.fiberMap i ⋙ fiberInclusion v (F.obj i) ⋙ Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    change Y.map _ ≫ 𝟙 _ = 𝟙 _ ≫ Y.map _
    erw [comp_id, id_comp, c.map_fiber' i f])

def onFiber (f : DerivedHom X (c.totalMap ⋙ Y)) (i : I) :
    DerivedHom (fiberInclusion s i ⋙ X) (c.fiberMap i ⋙ fiberInclusion v (F.obj i) ⋙ Y) :=
  res (fiberInclusion s i) f ≫ ho (fiberIso c Y i).hom

lemma fiberIso_natural {Y' : Grothendieck v ⥤ C} (g : DerivedHom Y Y') (i : I) :
    res (fiberInclusion s i) (res c.totalMap g) ≫ ho (fiberIso c Y' i).hom =
      ho (fiberIso c Y i).hom ≫ res (c.fiberMap i) (res (fiberInclusion v _) g) :=
  HoAction.natural ((res c.totalMap).trans (res (fiberInclusion s i)))
    ((res (fiberInclusion v _)).trans (res (c.fiberMap i)))
    (fun Y => ho (fiberIso c Y i).hom) (by
      intro Y Y' g
      simp only [HoAction.trans_apply, res_ho]
      erw [← ho_comp, ← ho_comp]
      congr 1
      exact NatTrans.ext (funext fun _ => (comp_id _).trans (id_comp _).symm)) g

lemma onFiber_post {Y' : Grothendieck v ⥤ C} (f : DerivedHom X (c.totalMap ⋙ Y))
    (g : DerivedHom Y Y') (i : I) :
    c.onFiber (f ≫ res c.totalMap g) i =
      c.onFiber f i ≫ res (c.fiberMap i) (res (fiberInclusion v _) g) := by
  rw [onFiber, HoAction.comp, assoc, fiberIso_natural, onFiber, assoc]

lemma onFiber_iso_iff [PointwiseConservative C] (f : DerivedHom X (c.totalMap ⋙ Y)) :
    IsIso f ↔ ∀ i, IsIso (c.onFiber f i) := by
  have h (i : I) : IsIso (ho (fiberIso c Y i).hom) := (WeakEq.iso _).isIso
  refine ⟨fun _ i => by unfold onFiber; infer_instance, fun w => ?_⟩

  apply (iso_fiberwise _).mpr
  intro i
  unfold onFiber at w
  exact IsIso.of_isIso_comp_right _ (ho (fiberIso c Y i).hom)

end

variable (c : s.Change t (𝟭 I))

def sliceFiber (i : I) (y : D i) :
    CostructuredArrow (c.fiberMap i) y ⥤
      CostructuredArrow c.totalMap ((fiberInclusion t i).obj y) where
  obj b := CostructuredArrow.mk (Y := (fiberInclusion s i).obj b.left) ((fiberInclusion t i).map b.hom)
  map {_ b} g := CostructuredArrow.homMk ((fiberInclusion s i).map g.left) (by
    change c.totalMap.map ((fiberInclusion s i).map g.left) ≫ (fiberInclusion t i).map b.hom =
      (fiberInclusion t i).map _
    erw [map_fiber', ← Functor.map_comp, CostructuredArrow.w g]
    rfl)
  map_id b := CostructuredArrow.hom_ext _ _ ((fiberInclusion s i).map_id _)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ ((fiberInclusion s i).map_comp _ _)

instance (i : I) (y : D i) : (c.sliceFiber i y).IsRightAdjoint := by
  apply rightAdjointOfUnit
  intro z
  let a : z.left.base ⟶ i := z.hom.base
  let b := (push z.left a).fiber
  let g : z.left ⟶ (fiberInclusion s i).obj b := canonicalMap z.left a
  have h := cocart_move c g (lift_cocart _ _ _)
  obtain ⟨k, hk, ek⟩ := h.exists_lift z.hom (𝟙 i) (comp_id _)
  obtain ⟨p, rfl⟩ := fiberInclusion_surj (s := t) (a := (c.fiberMap i).obj b) k ek
  refine ⟨CostructuredArrow.mk p, CostructuredArrow.homMk g hk,
    fun d => ?_⟩
  obtain ⟨inj, surj⟩ := canonicalMap_bij_res s z.left a d.left

  constructor
  · intro f₁ f₂ e
    exact CostructuredArrow.hom_ext _ _ (inj (congrArg (fun h => h.left) e))
  · intro k
    have e : c.totalMap.map k.left ≫ (fiberInclusion t i).map d.hom = z.hom :=
      CostructuredArrow.w k
    have dbase : k.left.base = a := (comp_id _).symm.trans (congrArg Grothendieck.Hom.base e)
    obtain ⟨f, hf⟩ := surj _ dbase
    refine ⟨CostructuredArrow.homMk f ?_, CostructuredArrow.hom_ext _ _ hf⟩
    apply fiberInclusion_inj (s := t)
    refine h.ext ?_ rfl
    erw [hk, (fiberInclusion t i).map_comp, ← c.map_fiber' i f, ← Functor.map_comp_assoc, hf, e]

variable {X : Grothendieck s ⥤ C} {Y : Grothendieck t ⥤ C}

lemma leftAt_onFiber (f : DerivedHom X (c.totalMap ⋙ Y)) (i : I) (y : D i) :
    leftAt (c.fiberMap i) (Y := fiberInclusion t i ⋙ Y) (c.onFiber f i) y =
      res (c.sliceFiber i y) (leftAt c.totalMap f ((fiberInclusion t i).obj y)) := by
  rw [leftAt, leftAt, onFiber, HoAction.comp, HoAction.comp, assoc, ← res_comp,
    ← res_comp, res_ho, res_ho, ← ho_comp]
  congr 2
  exact NatTrans.ext (funext fun _ => id_comp _)

lemma lan_iff [ExtendsLeft C] [PointwiseConservative C] (f : DerivedHom X (c.totalMap ⋙ Y)) :
    IsLan c.totalMap f ↔ ∀ i, IsLan (c.fiberMap i) (Y := fiberInclusion t i ⋙ Y)
      (c.onFiber f i) := by
  have k (i : I) (y : D i) :
      IsHocolim (leftAt (c.fiberMap i) (Y := fiberInclusion t i ⋙ Y) (c.onFiber f i) y) ↔
        IsHocolim (leftAt c.totalMap f ((fiberInclusion t i).obj y)) := by
    rw [leftAt_onFiber]
    exact (PreservesHocolim.of_adjunction
      (Adjunction.ofIsRightAdjoint (c.sliceFiber i y)) _).cocone_iff _
  simp only [isLan_iff]
  exact ⟨fun h i y => (k i y).mpr (h _), fun h y => (k y.base y.fiber).mp (h _ _)⟩

end IndexedCat.Change

namespace Grothendieck

def selections (i : I) (x : Grothendieck s) :
    Discrete (x.base ⟶ i) ⥤ StructuredArrow x (fiberInclusion s i) :=
  Discrete.functor fun a => StructuredArrow.mk (canonicalMap x a)

instance (i : I) (x : Grothendieck s) : (selections i x).IsLeftAdjoint := by
  let a (z : StructuredArrow x (fiberInclusion s i)) : Discrete (x.base ⟶ i) :=
    ⟨z.hom.base⟩
  let op (b : Discrete (x.base ⟶ i)) z (g : (selections i x).obj b ⟶ z) : b ⟶ a z :=
    eqToHom (by
      cases b
      exact congrArg Discrete.mk ((comp_id _).symm.trans
        (congrArg Hom.base (StructuredArrow.w g))))
  have bij (b) (z) : Function.Bijective (op b z) := by
    constructor
    · intro g h _
      refine StructuredArrow.hom_ext _ _
        ((canonicalMap_bij_res s x b.as z.right).1 ?_)
      exact (StructuredArrow.w g).trans (StructuredArrow.w h).symm
    · intro h
      obtain rfl : b = a z := congrArg Discrete.mk (Discrete.eq_of_hom h)
      exact ⟨StructuredArrow.homMk z.hom.fiber (factor s z.hom), Subsingleton.elim _ _⟩
  exact (Adjunction.adjunctionOfEquivRight
    (fun b z => Equiv.ofBijective _ (bij b z)) (by intros; exact Subsingleton.elim _ _)).isLeftAdjoint

lemma selections_preservesHolim (i : I) (x : Grothendieck s)
    (A : StructuredArrow x (fiberInclusion s i) ⥤ C) :
    PreservesHolim (selections i x) A :=
  PreservesHolim.of_adjunction (Adjunction.ofIsLeftAdjoint _) _

variable [ExtendsRight C] {i j : I}
  {X : B i ⥤ C} {Y : Grothendieck s ⥤ C}

lemma ran_fiberInclusion_iso {f : DerivedHom (fiberInclusion s i ⋙ Y) X}
    (hf : IsRan (fiberInclusion s i) f)
    {a b : B j} (g : a ⟶ b)
    (w : ∀ r : j ⟶ i, WeakEq (X.map ((s.act r).map g))) :
    IsIso (ho (Y.map ((fiberInclusion s j).map g))) := by
  let x := (fiberInclusion s j).obj a
  let y := (fiberInclusion s j).obj b
  let k := StructuredArrow.map (T := fiberInclusion s i) ((fiberInclusion s j).map g)
  let A := StructuredArrow.proj x (fiberInclusion s i) ⋙ X
  let α : selections i x ⟶ selections i y ⋙ k :=
    Discrete.natTrans fun r => StructuredArrow.homMk
      ((s.act r.as).map g) (lift_nat s r.as g).symm
  rw [hf.map_iso_iff]
  have : IsIso (ho (whiskerRight α A)) := WeakEq.isIso (show WeakEq _ from fun r => w r.as)
  exact (selections_preservesHolim i y (k ⋙ A)).then_iff.mp
    ((PreservesHolim.mate_iff α A).mp (selections_preservesHolim i x A))

end Grothendieck

end

end OAI.CategoryTheory.DG
