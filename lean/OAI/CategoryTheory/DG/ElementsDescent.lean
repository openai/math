import OAI.CategoryTheory.DG.ChangeOfIndex
import OAI.CategoryTheory.DG.SimplexTest
import OAI.CategoryTheory.DG.StringDescent

/-!
The string criterion gives a comparison of homotopy limits on categories of elements.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

/-! ## Category of elements on a `Grothendieck` -/

section

open CategoryOfElements

section
variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {P : I ⥤ Type}

lemma element_eq {x y : P.Elements} (e : x.1 = y.1)
    (h : P.map (eqToHom e) x.2 = y.2) : x = y := by
  obtain @⟨i, a⟩ := x
  obtain @⟨j, b⟩ := y
  change i = j at e
  subst j
  have : a = b := (P.map_id_apply i a).symm.trans h
  subst b; rfl

lemma element_val {x y : P.Elements} (e : x = y) :
    P.map (eqToHom (congrArg CategoryTheory.Functor.Elements.obj e)) x.2 = y.2 := by subst y; exact P.map_id_apply _ _

lemma functor_elements_ext {F G : J ⥤ P.Elements}
    (h : F ⋙ CategoryTheory.Functor.Elements.π P = G ⋙ CategoryTheory.Functor.Elements.π P)
    (k : ∀ j, P.map (eqToHom (congrArg (fun T => T.obj j) h)) (F.obj j).2 = (G.obj j).2) :
    F = G := by
  refine CategoryTheory.Functor.ext (fun j => element_eq _ (k j)) fun i j f => ?_
  apply (CategoryTheory.Functor.Elements.π P).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact cast_map h f

lemma functor_elements_ext_initial {F G : J ⥤ P.Elements}
    (h : F ⋙ CategoryTheory.Functor.Elements.π P = G ⋙ CategoryTheory.Functor.Elements.π P) {j : J}
      (k : F.obj j = G.obj j)
    (r : ∀ i, j ⟶ i) : F = G := by
  apply functor_elements_ext h
  intro i
  erw [← (F.map (r i)).2, ← P.map_comp_apply]
  have e := cast_map h (r i)
  change (F.map _).1 = _ ≫ (G.map (r i)).1 ≫ _ at e
  erw [e, assoc, assoc, eqToHom_trans, eqToHom_refl, comp_id, P.map_comp_apply,
    element_val k]
  exact (G.map (r i)).2

end

namespace IndexedCat

open Grothendieck

variable {I : Type} [SmallCategory I]
  {B : I → Type} [∀ i, SmallCategory (B i)]
  {s : IndexedCat B}
  (X : Grothendieck s ⥤ Type)

def elAct {i j : I} (f : i ⟶ j) :
    (fiberInclusion s i ⋙ X).Elements ⥤ (fiberInclusion s j ⋙ X).Elements :=
  mapElements (s.act f) (whiskerRight (liftNat f) X)

def elements : IndexedCat (fun i => (fiberInclusion s i ⋙ X).Elements) where
  act := elAct X
  id_act i := by
    refine functor_elements_ext (congrArg (CategoryTheory.Functor.Elements.π _ ⋙ ·) (s.id_act i))
      fun x => ?_
    change X.map ((fiberInclusion s i).map _) (X.map (lift s (𝟙 i) x.1) x.2) = x.2
    rw [← X.map_comp_apply]
    refine Eq.trans (congrArg (fun g => X.map g x.2) ?_) (X.map_id_apply _ _)
    exact Grothendieck.ext (id_comp _) (by simp)
  comp_act f g := by
    refine functor_elements_ext (congrArg (CategoryTheory.Functor.Elements.π _ ⋙ ·)
        (s.comp_act f g)) fun x => ?_
    change X.map ((fiberInclusion s _).map _) (X.map (lift s (f ≫ g) x.1) x.2) =
      X.map (lift s g _) (X.map (lift s f x.1) x.2)
    erw [← X.map_comp_apply, ← X.map_comp_apply]
    exact congrArg (fun k => X.map k x.2) (Grothendieck.ext (comp_id _) (by simp))

variable {X} {Y : Grothendieck s ⥤ Type}

def onElements (a : X ⟶ Y) : (elements X).Change (elements Y) (𝟭 I) where
  fiberMap i := (whiskerLeft (fiberInclusion s i) a).mapElements
  match_act f := functor_elements_ext rfl fun x => by
    erw [eqToHom_refl, Functor.map_id_apply]
    exact (a.naturality_apply (lift s f x.1) x.2).symm

def forgetEl (X : Grothendieck s ⥤ Type) : (elements X).Change s (𝟭 I) where
  fiberMap _ := CategoryTheory.Functor.Elements.π _
  match_act _ := rfl

lemma bundled {x y : Grothendieck s} (f : x ⟶ y) (a : X.obj x) :
    X.map f a = (fiberInclusion s y.base ⋙ X).map f.fiber (X.map (lift s f.base x.fiber) a) := by
  conv_lhs => rw [← factor s f, X.map_comp_apply]
  rfl

variable (X)

def toElements : Grothendieck (elements X) ⥤ X.Elements where
  obj x := X.elementsMk ((forgetEl X).totalMap.obj x) x.fiber.2
  map f := ⟨(forgetEl X).totalMap.map f, (bundled _ _).trans f.fiber.2⟩
  map_id _ := CategoryTheory.Functor.Elements.Hom.ext ((forgetEl X).totalMap.map_id _)
  map_comp _ _ := CategoryTheory.Functor.Elements.Hom.ext ((forgetEl X).totalMap.map_comp ..)

def fromElements {x y : Grothendieck (elements X)} (f : (toElements X).obj x ⟶
      (toElements X).obj y) :
    x ⟶ y :=
  ⟨f.1.base, f.1.fiber, (bundled _ _).symm.trans f.2⟩

instance : (toElements X).Full where
  map_surjective f := ⟨fromElements X f, rfl⟩

instance : (toElements X).Faithful where
  map_injective {_ _} := Function.LeftInverse.injective (g := fromElements X) (fun _ => rfl)

lemma localDiagramEquiv_toElements :
    LocalDiagramEquiv SmallSSet (cocart (elements X)) (ElementsComparison.overSteps s X)
      (toElements X) := by
  apply LocalDiagramEquiv.of_onto (fun z => ⟨⟨z.1.base, .mk (obj := z.1.fiber) z.2⟩, rfl⟩)
  intro _ _ f
  change _ ↔ cocart s ((forgetEl X).totalMap.map f)
  rw [mem_cocart_iff, mem_cocart_iff]
  exact (isIso_iff_of_reflects_iso f.fiber (CategoryTheory.Functor.Elements.π _)).symm

variable {X}

lemma toElements_square (a : X ⟶ Y) :
    toElements X ⋙ a.mapElements = (onElements a).totalMap ⋙ toElements Y := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]
  refine CategoryTheory.Functor.Elements.Hom.ext (Grothendieck.ext rfl ?_)
  change f.fiber.1 = eqToHom _ ≫
    (CategoryTheory.Functor.Elements.π _).map ((onElements a).totalMap.map f).fiber
  erw [Change.totalMap_fiber, Functor.map_comp, eqToHom_map, eqToHom_refl, id_comp]
  exact (id_comp f.fiber.1).symm

lemma localDiagramEquiv_mapElements {a : X ⟶ Y}
    (h : (onElements a).StringEquivalences) :
    LocalDiagramEquiv SmallSSet (ElementsComparison.overSteps s X)
      (ElementsComparison.overSteps s Y) a.mapElements := by
  apply (localDiagramEquiv_toElements X).right
  · rw [toElements_square]
    exact h.localDiagramEquiv.comp (localDiagramEquiv_toElements Y)
  · exact fun hY _ _ _ hf => hY _ hf

end IndexedCat

end

section

namespace IndexedCat.ConstantObjects

open Grothendieck MonoidalCategory

variable {I : Type} [SmallCategory I]
  {B : I → Type} [∀ i, SmallCategory (B i)] {s : IndexedCat B}
  {O : Type} (r : s.ConstantObjects O)
  (n : ℕ)
  (X : Grothendieck s ⥤ Type)

def tails (o : O) : I ⥤ Type where
  obj i := {q : ComposableArrows (B i) n // q.obj 0 = r.obj i o}
  map f := ↾fun q => ⟨q.1 ⋙ s.act f,
    (congrArg (s.act f).obj q.2).trans (r.agree f o)⟩
  map_id i := ConcreteCategory.hom_ext _ _ fun q =>
    Subtype.ext ((s.chains n).map_id_apply i q.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun q =>
    Subtype.ext ((s.chains n).map_comp_apply f g q.1)

abbrev piece (o : O) : I ⥤ Type :=
  r.tails n o ⊗ (r.sec o ⋙ X)

variable {r n X} {i : I} {o : O}

def label (d : (r.piece n X o).obj i) :
    ComposableArrows (fiberInclusion s i ⋙ X).Elements n where
  obj j := ⟨(fiberInclusion s i ⋙ X).map (eqToHom d.1.2.symm ≫
    d.1.1.map (homOfLE (Fin.zero_le j))) d.2⟩
  map a := ⟨d.1.1.map a, by
    dsimp only
    erw [← Functor.map_comp_apply, assoc, ← Functor.map_comp]; rfl⟩
  map_id _ := CategoryTheory.Functor.Elements.Hom.ext (d.1.1.map_id _)
  map_comp _ _ := CategoryTheory.Functor.Elements.Hom.ext (d.1.1.map_comp ..)

lemma origin (d : (r.piece n X o).obj i) :
    (label d).obj 0 = .mk (obj := r.obj i o) d.2 := by
  refine element_eq d.1.2 ?_
  dsimp only [label]
  erw [← Functor.map_comp_apply, d.1.1.map_id 0, comp_id, eqToHom_trans,
    eqToHom_refl, Functor.map_id_apply]

lemma act_start {j : I} (f : i ⟶ j) (z : X.obj ((r.sec o).obj i)) :
    ((elements X).act f).obj (.mk (obj := r.obj i o) z) =
      .mk (obj := r.obj j o) (X.map ((r.sec o).map f) z) := by
  refine element_eq (r.agree f o) ?_
  exact (bundled ((r.sec o).map f) z).symm

variable (r n X)

def enter (o : O) : r.piece n X o ⟶ (elements X).chains n where
  app _ := ↾label
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro d
    change label ((r.piece n X o).map f d) = label d ⋙ (elements X).act f
    refine functor_elements_ext_initial rfl (j := 0) ?_ (fun _ => homOfLE (Fin.zero_le _))
    change _ = ((elements X).act f).obj ((label d).obj 0)
    rw [origin, origin, act_start]
    rfl

open CategoryOfElements

lemma bijective_label (r : s.ConstantObjects O) (n : ℕ) (X : Grothendieck s ⥤ Type) (i : I) :
    Function.Bijective (fun d : (Σ o, (r.piece n X o).obj i) => label d.2) := by
  constructor
  · rintro ⟨o, d⟩ ⟨p, d'⟩ h
    change label d = label d' at h
    have e := congrArg (fun L => L.obj 0) h
    rw [origin, origin] at e
    obtain rfl : o = p := (r.bijective i).1 (congrArg CategoryTheory.Functor.Elements.obj e)
    congr 1
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun L => L ⋙ CategoryTheory.Functor.Elements.π _) h)
    · have := element_val e
      erw [eqToHom_refl, Functor.map_id_apply] at this
      exact this
  · intro L
    obtain ⟨o, e⟩ := (r.bijective i).2 (L.obj 0).1
    refine ⟨⟨o, ⟨L ⋙ CategoryTheory.Functor.Elements.π _, e.symm⟩, (fiberInclusion s i ⋙ X).map
          (eqToHom e.symm) (L.obj 0).2⟩, ?_⟩
    exact functor_elements_ext_initial rfl
      ((origin _).trans (element_eq e.symm rfl).symm) (fun _ => homOfLE (Fin.zero_le _))

open Limits SimplicialHomotopy

local notation "Test" => SimplexCategoryᵒᵖ

def pieces (u : Test ⥤ I) : Cofan (fun o => (u ⋙ r.piece n X o : SmallSSet)) :=
  Cofan.mk _ (fun o => Functor.whiskerLeft u (r.enter n X o))

def piecesColimit (u : Test ⥤ I) : IsColimit (r.pieces n X u) :=
  evaluationJointlyReflectsColimits _ fun k =>
    (Cofan.isColimitMapCoconeEquiv _ _ _).symm
      (((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mpr
        (bijective_label r n X (u.obj k))).some)

variable {X} {Y : Grothendieck s ⥤ Type}

/-- On summands. -/
abbrev pieceArrow (o : O) (a : X ⟶ Y) :
    r.piece n X o ⟶ r.piece n Y o :=
  𝟙 (r.tails n o) ⊗ₘ Functor.whiskerLeft (r.sec o) a

lemma enter_arrow (o : O) (a : X ⟶ Y) :
    r.enter n X o ≫ (onElements a).chains n =
      r.pieceArrow n o a ≫ r.enter n Y o := by
  refine NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun d => ?_)
  change label d ⋙ (onElements a).fiberMap i =
    label ((r.pieceArrow n o a).app i d)
  refine functor_elements_ext_initial rfl (j := 0) ?_ (fun _ => homOfLE (Fin.zero_le _))
  change ((onElements a).fiberMap i).obj ((label d).obj 0) = _
  rw [origin, origin]
  rfl

lemma onElements_strings {u : Test ⥤ I} (hu : HomotopyFinal u) (a : X ⟶ Y)
    (h : ∀ o, WeakEq (Functor.whiskerLeft (u ⋙ r.sec o) a)) :
    (onElements a).StringEquivalences := by
  rw [Change.strings_iff_chains]
  intro n
  rw [hu.test_over (𝟭 I) hu]
  have := weakEq_coprod O
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition (W := equivs SmallSSet)
    _ _ _ _ (r.piecesColimit n X u) (r.piecesColimit n Y u)
    (Discrete.natTrans fun o => Functor.whiskerLeft u (r.pieceArrow n o.as a))
    (fun o => weakEq_tensor (WeakEq.id (u ⋙ r.tails n o.as)) (h o.as))
    _ (fun o => congrArg (Functor.whiskerLeft u) (r.enter_arrow n o.as a))

lemma localDiagramEquiv
    {u : Test ⥤ I} (hu : HomotopyFinal u) (a : X ⟶ Y)
    (h : ∀ o, WeakEq (Functor.whiskerLeft (u ⋙ r.sec o) a)) :
    LocalDiagramEquiv SmallSSet (ElementsComparison.overSteps s X)
      (ElementsComparison.overSteps s Y) a.mapElements :=
  localDiagramEquiv_mapElements (r.onElements_strings hu a h)

end IndexedCat.ConstantObjects

end

namespace IndexedCat

open Grothendieck _root_.CategoryTheory.Prod

variable {I : Type} [SmallCategory I]
  {B : I → Type} [∀ i, SmallCategory (B i)] {s : IndexedCat B}

section

variable (K : Type) [SmallCategory K]

def productIndex (s : IndexedCat B) : IndexedCat (fun p : K × I => B p.2) where
  act f := s.act f.2
  id_act p := s.id_act p.2
  comp_act f g := s.comp_act f.2 g.2

abbrev fromTotal (s : IndexedCat B) : Grothendieck (s.productIndex K) ⥤ K × Grothendieck s where
  obj x := (x.base.1, ⟨x.base.2, x.fiber⟩)
  map f := f.base.1 ×ₘ ⟨f.base.2, f.fiber⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev toTotal (s : IndexedCat B) : K × Grothendieck s ⥤ Grothendieck (s.productIndex K) where
  obj x := ⟨(x.1, x.2.base), x.2.fiber⟩
  map f := ⟨f.1 ×ₘ f.2.base, f.2.fiber⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def ConstantObjects.productIndex {O : Type} (r : s.ConstantObjects O) :
    (s.productIndex K).ConstantObjects O where
  obj p := r.obj p.2
  agree f := r.agree f.2
  bijective p := r.bijective p.2

lemma preservesHolim_unpack (F : K × Grothendieck s ⥤ Type) (Y : F.Elements ⥤ SmallSSet) :
    PreservesHolim (Elements.precomp (s.fromTotal K) F) Y := by
  let e : (s.fromTotal K ⋙ F).Elements ≌ F.Elements := {
    functor := Elements.precomp (s.fromTotal K) F
    inverse := Elements.precomp (s.toTotal K) (s.fromTotal K ⋙ F)
    unitIso := Iso.refl _
    counitIso := Iso.refl _ }
  exact PreservesHolim.of_adjunction e.toAdjunction Y

open Limits

lemma preservesHolim_productIndex [HasInitial K] (X : Grothendieck s ⥤ Type)
    (Y : X.Elements ⥤ SmallSSet) :
    PreservesHolim (Elements.precomp (s.fromTotal K ⋙ snd _ _) X) Y := by
  refine PreservesHolim.trans (u := Elements.precomp (s.fromTotal K) (snd _ _ ⋙ X))
    (v := Elements.precomp (snd K _) X)
    (preservesHolim_unpack K (snd _ _ ⋙ X) (Elements.precomp (snd K _) X ⋙ Y)) ?_
  apply PreservesHolim.by_unit
  intro y
  refine ⟨.mk (obj := (⊥_ K, y.1)) y.2, 𝟙 y, WeakEq.iso _, fun x f => ?_⟩
  refine ⟨⟨initial.to _ ×ₘ f.1, f.2⟩, id_comp f, ?_⟩
  intro g h
  rw [id_comp] at h
  exact CategoryTheory.Functor.Elements.Hom.ext (Prod.hom_ext (initial.hom_ext ..)
      (congrArg CategoryTheory.Functor.Elements.Hom.hom h))

end

local notation "T" => SimplexCategoryᵒᵖ

lemma ConstantObjects.diag {O : Type}
    (r : s.ConstantObjects O) {u : T ⥤ I} (hu : HomotopyFinal u)
    {X : Grothendieck s ⥤ Type} {F : T × Grothendieck s ⥤ Type}
    (a : F ⟶ snd _ _ ⋙ X)
    (h : ∀ o, WeakEq (whiskerLeft ((𝟭 _).prod' (u ⋙ r.sec o)) a))
    {Y : X.Elements ⥤ SmallSSet} (hY : Inverts (ElementsComparison.overSteps s X) Y) :
    PreservesHolim (mapElements _ a) Y := by
  refine (preservesHolim_unpack T F (mapElements _ a ⋙ Y)).then_iff.mp ?_
  let b := whiskerLeft (s.fromTotal T) a
  refine PreservesHolim.trans (u := b.mapElements)
    (v := Elements.precomp (s.fromTotal T ⋙ snd _ _) X) ?_ (preservesHolim_productIndex T X Y)
  apply ((r.productIndex T).localDiagramEquiv ((HomotopyFinal.right_adjoint (𝟭 _)).pair hu) b
      h).preservesHolim
  intro _ _ f hf
  apply hY
  exact (mem_cocart_iff _).mpr ((mem_cocart_iff f.hom).mp hf)

instance : ElementsComparison.ElementTest where
  preservesHolim r _ _ a h _ hY := (r.localDiagramEquiv homotopyFinal_prism a h).preservesHolim hY
  preservesHolim_diag r _ _ a h _ hY := r.diag homotopyFinal_prism a h hY

end IndexedCat

end

end OAI.CategoryTheory.DG
