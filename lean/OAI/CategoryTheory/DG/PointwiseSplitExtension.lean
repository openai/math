import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import OAI.CategoryTheory.DG.SplitExtension

/-!
A pointwise extension on active arrows carries induced split maps. The comparison with monoidal
postcomposition is given by the adjunction mate.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe v w u s

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasColimitsOfSize.{0, 0} C]
  {D : Type s} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
  [HasColimitsOfSize.{0, 0} D]

namespace SplitExtension
open ActiveCat

def constUnitMap (J : Type) [SmallCategory J] (L : C ⥤ D)
    (e : L.obj (𝟙_ C) ⟶ 𝟙_ D) :
    (const J).obj (𝟙_ C) ⋙ L ⟶ (const J).obj (𝟙_ D) where
  app _ := e
  naturality _ _ _ := by simp

end SplitExtension

namespace SplitDiagram

open ActiveCat SplitExtension OplaxMonoidal

omit [HasColimitsOfSize.{0, 0} C] in
lemma iso_of_iso_apps {X Y : SplitDiagram J C} (f : X ⟶ Y) [∀ x, IsIso (f.app x)] : IsIso f := by
  refine ⟨{
    app := fun x => CategoryTheory.inv (f.app x)
    natural := fun hg => by
      rw [← cancel_epi (f.app _), ← f.natural_assoc hg,
        IsIso.hom_inv_id, comp_id, IsIso.hom_inv_id_assoc]
    unit := fun e => by rw [← cancel_epi (f.app _), IsIso.hom_inv_id_assoc, f.unit]
    split := fun c => by
      rw [← cancel_epi (f.app _), IsIso.hom_inv_id_assoc, f.split_assoc,
        tensorHom_comp_tensorHom, IsIso.hom_inv_id, IsIso.hom_inv_id]
      simp
  }, Hom.ext (funext (fun x => IsIso.hom_inv_id (f.app x))),
     Hom.ext (funext (fun x => IsIso.inv_hom_id (f.app x)))⟩

omit [HasColimitsOfSize.{0, 0} C] in
lemma iso_of_iso_activeCat {X Y : SplitDiagram J C} (f : X ⟶ Y)
    (h : IsIso ((forget J C).map f)) : IsIso f := by
  have : ∀ x, IsIso (f.app x) := fun x =>
    inferInstanceAs (IsIso (((forget J C).map f).app ⟨x⟩))
  exact iso_of_iso_apps f

def initialOfFillLan (X : SplitDiagram J C) [X.activeCat.IsLeftKanExtension X.fill] : IsInitial X :=
  letI := iso_of_iso_activeCat (initial.to X)
    ((isLeftKanExtension_iff_isIso (F' := (⊥_ (SplitDiagram J C)).activeCat)
          (F'' := X.activeCat) _ _ _ (fill_natural _)).mp inferInstance)
  initialIsInitial.ofIso (asIso (initial.to X))

end SplitDiagram

variable (L : C ⥤ D) [PreservesColimitsOfSize.{0, 0} L]

omit [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalCategory D] [SymmetricCategory D]
    [HasColimitsOfSize.{0, 0} D] in

lemma SplitExtension.crossLan {A B : Type} [SmallCategory A] [SmallCategory B]
    {P : A ⥤ B} {X : A ⥤ C} {Y : B ⥤ C} (u : X ⟶ P ⋙ Y)
    [Y.IsLeftKanExtension u] :
    (Y ⋙ L).IsLeftKanExtension (L := P) (whiskerRight u L) := by
  apply LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
    (E := LeftExtension.mk (L := P) (Y ⋙ L) (whiskerRight u L))
  intro b
  refine IsColimit.ofIsoColimit
    (isColimitOfPreserves L (isPointwiseLeftKanExtensionOfIsLeftKanExtension Y u b))
    (Cocone.ext (Iso.refl _) ?_)
  intro i
  erw [Iso.refl_hom, comp_id]
  exact L.map_comp _ _

variable [L.Braided]

namespace SplitDiagram
open ActiveCat SplitExtension OplaxMonoidal

def postInitial {X : SplitDiagram J C} (h : IsInitial X) : IsInitial ((post J L).obj X) := by
  have := fillLan h
  let Y := (post J L).obj X
  haveI : IsIso (constUnitMap (Nullary J) L (η L)) := by
    have : ∀ b, IsIso ((constUnitMap (Nullary J) L (η L)).app b) :=
      fun _ => inferInstanceAs (IsIso (η L))
    exact NatIso.isIso_of_isIso_app _
  haveI : Y.activeCat.IsLeftKanExtension Y.fill := by
    refine (isLeftKanExtension_iff_of_iso₂ (F₁' := X.activeCat ⋙ L)
      (whiskerRight X.fill L) Y.fill (asIso (constUnitMap _ L (η L)))
      (Iso.refl _) ?_).mp (crossLan L X.fill)
    apply NatTrans.ext
    funext b
    change L.map (X.unit b.property).inv ≫ 𝟙 _ = η L ≫ (Y.unit b.property).inv
    erw [comp_id, ← cancel_mono (Y.unit b.property).hom, assoc,
      Iso.inv_hom_id, comp_id, post_obj_unit,
      ← L.map_comp_assoc, Iso.inv_hom_id, L.map_id, id_comp]
  exact initialOfFillLan Y

local instance postConnected (I : Type) [SmallCategory I] [IsConnected I] :
    PreservesColimitsOfShape I (post J L) := by
  have : PreservesColimitsOfShape I (post J L ⋙ forget J D) :=
    inferInstanceAs (PreservesColimitsOfShape I
      (forget J C ⋙ (whiskeringRight _ _ _).obj L))
  refine ⟨fun {X} => ⟨fun {T} h => ⟨isColimitOfReflects (forget J D) ?_⟩⟩⟩
  exact isColimitOfPreserves (post J L ⋙ forget J D) h

instance : PreservesColimitsOfSize.{0, 0} (post J L) := by
  have hσ (I : Type) (X : I → SplitDiagram J C) :
      IsIso (sigmaComparison (post J L) X) := by
    refine (Coproduct.initial_square X (post J L)).isIso_inl_of_isIso ?_
    let e := postInitial L (J := J) initialIsInitial
    exact ⟨e.to _, Sigma.hom_ext _ _ (fun _ => e.hom_ext _ _), e.hom_ext _ _⟩
  have (I : Type) (X : I → SplitDiagram J C) : PreservesColimit (Discrete.functor X) (post J L) :=
    PreservesCoproduct.of_iso_comparison ..
  have (I : Type) : PreservesColimitsOfShape (Discrete I) (post J L) :=
    ⟨preservesColimit_of_iso_diagram _ Discrete.natIsoFunctor.symm⟩
  exact preservesColimits_of_preservesCoequalizers_and_coproducts _

end SplitDiagram

variable {K : Type} [SmallCategory K] [HasProjections K]
  {F : J ⥤ K} (h : PreservesSlots F)

namespace SplitExtension

lemma isIso_of_pushouts {A : Type u} [Category.{v} A]
    {z x y p z' x' y' p' : A}
    {f : z ⟶ x} {g : z ⟶ y} {l : x ⟶ p} {r : y ⟶ p}
    {f' : z' ⟶ x'} {g' : z' ⟶ y'} {l' : x' ⟶ p'} {r' : y' ⟶ p'}
    (s : IsPushout f g l r) (s' : IsPushout f' g' l' r')
    (u : z ⟶ z') (v : x ⟶ x') (w : y ⟶ y') (t : p ⟶ p')
    (cf : f ≫ v = u ≫ f') (cg : g ≫ w = u ≫ g')
    (cl : l ≫ t = v ≫ l') (cr : r ≫ t = w ≫ r')
    (iu : IsIso u) (iv : IsIso v) (iw : IsIso w) : IsIso t := by
  have s₂ : IsPushout f g (l ≫ t) (r ≫ t) :=
    s'.of_iso' (asIso u) (asIso v) (asIso w) (Iso.refl _)
      cf.symm cg.symm (by simp [cl]) (by simp [cr])
  obtain ⟨i, e, d⟩ := s₂.exists_desc l r s.w
  refine ⟨i, s.hom_ext ?_ ?_, s₂.hom_ext ?_ ?_⟩
  · rw [← assoc, e, comp_id]
  · rw [← assoc, d, comp_id]
  · rw [← assoc, e, comp_id]
  · rw [← assoc, d, comp_id]

end SplitExtension

namespace PreservesSlots
open SplitExtension SplitDiagram

def extensionMate :
    SplitDiagram.post J L ⋙ h.splitExtension D ⟶ h.splitExtension C ⋙ SplitDiagram.post K L :=
  ((mateEquiv (h.splitExtensionAdj C) (h.splitExtensionAdj D)).symm
    (.mk (h.pull C) (SplitDiagram.post K L) (SplitDiagram.post J L) (h.pull D)
      (𝟙 _))).natTrans

omit [PreservesColimitsOfSize.{0, 0} L] in
theorem extensionMate_unit (X : SplitDiagram J C) :
    (h.splitExtensionAdj D).unit.app ((SplitDiagram.post J L).obj X) ≫
      (h.pull D).map ((h.extensionMate L).app X) =
    (SplitDiagram.post J L).map ((h.splitExtensionAdj C).unit.app X) :=
  (unit_mateEquiv_symm (h.splitExtensionAdj C) (h.splitExtensionAdj D)
      (.mk (h.pull C) (SplitDiagram.post K L) (SplitDiagram.post J L) (h.pull D) (𝟙 _)) X).symm.trans
    (comp_id _)

local notation "W" => CategoryTheory.Functor.obj (whiskeringRight (ActiveCat K) C D) L
local notation "V" => CategoryTheory.Functor.obj (whiskeringRight (ActiveCat J) C D) L
local notation "R" => CategoryTheory.Functor.obj (whiskeringLeft _ _ C) (PreservesCuts.activeCat (PreservesSlots.toPreservesCuts h))
local notation "R'" => CategoryTheory.Functor.obj (whiskeringLeft _ _ D) (PreservesCuts.activeCat (PreservesSlots.toPreservesCuts h))

def lanMate : V ⋙ h.activeCat.lan ⟶ h.activeCat.lan ⋙ W :=
  ((mateEquiv (h.activeCat.lanAdjunction C) (h.activeCat.lanAdjunction D)).symm
    (.mk R W V R' (𝟙 _))).natTrans

section
omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D] [L.Braided]

omit [PreservesColimitsOfSize.{0, 0} L] in
lemma lanMate_unit (A : ActiveCat J ⥤ C) :
    h.activeCat.lanUnit.app ((V).obj A) ≫ (R').map ((h.lanMate L).app A) =
    (V).map (h.activeCat.lanUnit.app A) := by
  rw [← lanAdjunction_unit, ← lanAdjunction_unit]
  exact (unit_mateEquiv_symm (h.activeCat.lanAdjunction C) (h.activeCat.lanAdjunction D)
    (.mk R W V R' (𝟙 _)) A).symm.trans (comp_id _)

lemma lanMate_iso (A : ActiveCat J ⥤ C) : IsIso ((h.lanMate L).app A) :=
  (isLeftKanExtension_iff_isIso
    (F' := h.activeCat.lan.obj ((V).obj A)) (F'' := h.activeCat.lan.obj A ⋙ L)
    ((h.lanMate L).app A)
    (h.activeCat.lanUnit.app ((V).obj A)) ((V).map (h.activeCat.lanUnit.app A))
    (h.lanMate_unit L A)).mp (crossLan L (h.activeCat.lanUnit.app A))

end

omit [PreservesColimitsOfSize.{0, 0} L] in

lemma lanMate_extensionMate (X : SplitDiagram J C) :
    (h.normalizeLan D).app ((SplitDiagram.post J L).obj X) ≫
      (SplitDiagram.forget K D).map ((h.extensionMate L).app X) =
    (h.lanMate L).app X.activeCat ≫ (W).map ((h.normalizeLan C).app X) := by
  apply ((h.activeCat.lanAdjunction D).homEquiv ((V).obj X.activeCat) _).injective
  erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    lanAdjunction_unit, (R').map_comp, ← assoc, h.normalizeLan_unit ((post J L).obj X),
    (R').map_comp, ← assoc, h.lanMate_unit L X.activeCat]

  erw [← (forget J D).map_comp _ ((h.pull D).map ((h.extensionMate L).app X)),
    h.extensionMate_unit L X, ← (V).map_comp _ (whiskerLeft h.activeCat ((h.normalizeLan C).app X)),
    h.normalizeLan_unit]
  rfl

lemma extensionMate_iso (X : SplitDiagram J C) : IsIso ((h.extensionMate L).app X) := by
  let i : SplitDiagram J C := ⊥_ _
  have : IsIso ((h.extensionMate L).app i) :=
    isIso_of_isInitial
      (initialIsInitial.isInitialObj (post J L ⋙ h.splitExtension D))
      (initialIsInitial.isInitialObj (h.splitExtension C ⋙ post K L)) _
  let f := initial.to X
  apply iso_of_iso_activeCat
  refine isIso_of_pushouts (h.normalizeLan_push ((post J L).map f)) ((h.normalizeLan_push f).map W)
    ((h.lanMate L).app i.activeCat) ((h.lanMate L).app X.activeCat)
    ((forget K D).map ((h.extensionMate L).app i)) _
    ((h.lanMate L).naturality ((forget J C).map f))
    (h.lanMate_extensionMate L i) (h.lanMate_extensionMate L X) ?_
    (h.lanMate_iso L _) (h.lanMate_iso L _) inferInstance
  have hw := congrArg ((forget K D).map) ((h.extensionMate L).naturality f)
  rw [(forget K D).map_comp, (forget K D).map_comp] at hw
  exact hw

instance : IsIso (h.extensionMate L) := by
  have := h.extensionMate_iso L
  exact NatIso.isIso_of_isIso_app _

end PreservesSlots

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

open Limits MonoidalCategory

variable {J K : Type} [SmallCategory J] [HasProjections J] [SmallCategory K] [HasProjections K]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {F : J ⥤ K} (h : PreservesSlots F)
  (X : SplitDiagram J C)

namespace SplitExtension

structure Pointwise where
  base : ActiveCat K ⥤ C
  inclusion : X.activeCat ⟶ h.activeCat ⋙ base
  pointwise : (LeftExtension.mk _ inclusion).IsPointwiseLeftKanExtension

namespace Pointwise

variable {h} {X} (N : Pointwise h X)

abbrev obj (y : K) := N.base.obj ⟨y⟩

variable {x : J} {y : K}

def map {z : K} {g : y ⟶ z} (hg : Active g) : N.obj y ⟶ N.obj z :=
  N.base.map ⟨g, hg⟩

def leg {f : F.obj x ⟶ y} (hf : Active f) : X.obj x ⟶ N.obj y :=
  N.inclusion.app ⟨x⟩ ≫ N.map hf

lemma leg_id (x : J) :
    N.leg (x := x) (Active.id (F.obj x)) = N.inclusion.app ⟨x⟩ := by
  unfold leg map
  erw [N.base.map_id ⟨F.obj x⟩, comp_id]

@[reassoc]
lemma legPre {w : J} {u : w ⟶ x} (hu : Active u)
    {f : F.obj x ⟶ y} (hf : Active f) :
    X.map hu ≫ N.leg hf = N.leg ((h.active hu).comp hf) := by
  unfold leg map
  erw [N.inclusion.naturality_assoc (show (⟨w⟩ : ActiveCat J) ⟶ ⟨x⟩ from ⟨_, hu⟩),
    Functor.comp_map, ← map_comp]
  rfl

@[reassoc]
lemma legPost {f : F.obj x ⟶ y} (hf : Active f)
    {z : K} {g : y ⟶ z} (hg : Active g) :
    N.leg hf ≫ N.map hg = N.leg (hf.comp hg) := by
  unfold leg map
  rw [assoc, ← map_comp]; rfl

lemma hom_ext {z : C} {l r : N.obj y ⟶ z}
    (H : ∀ {x : J} {f : F.obj x ⟶ y} (hf : Active f),
      N.leg hf ≫ l = N.leg hf ≫ r) : l = r :=
  (N.pointwise _).hom_ext (fun _ => H _)

section reach
variable {z : C}
  (k : ∀ {x : J} {f : F.obj x ⟶ y}, Active f → (X.obj x ⟶ z))
  (H : ∀ {w x : J} {u : w ⟶ x}
    {f : F.obj x ⟶ y} (hu : Active u) (hf : Active f),
    X.map hu ≫ k hf = k ((h.active hu).comp hf))

include H in
def cocone : Cocone (CostructuredArrow.proj h.activeCat ⟨y⟩ ⋙ X.activeCat) where
  pt := z
  ι := {
    app i := k i.hom.active
    naturality i j g := by
      erw [H g.left.active j.hom.active, comp_id]
      have : ∀ f f' : h.activeCat.obj i.left ⟶ ⟨y⟩, f = f' → k f.active = k f'.active :=
        by rintro _ _ rfl; rfl
      exact this _ _ (CostructuredArrow.w g) }

def desc : N.obj y ⟶ z :=
  (N.pointwise ⟨y⟩).desc (cocone (h := h) k H)

lemma leg_desc {f : F.obj x ⟶ y} (hf : Active f) :
    N.leg hf ≫ N.desc k H = k hf :=
  (N.pointwise ⟨y⟩).fac (cocone (h := h) k H)
    (CostructuredArrow.mk (show h.activeCat.obj (⟨x⟩ : ActiveCat J) ⟶ _ from ⟨_, hf⟩))

end reach

open ActiveLan

def unit (e : IsEmpty (Slot y)) : Pointwise.obj N y ⟶ 𝟙_ C :=
  Pointwise.desc N (fun hf => (X.unit (blank h hf e)).hom)
    (fun hu _ => X.unit_natural hu _ _)

lemma leg_unit {f : F.obj x ⟶ y} (hf : Active f) (e : IsEmpty (Slot y)) :
    Pointwise.leg N hf ≫ Pointwise.unit N e = (X.unit (blank h hf e)).hom := by
  apply Pointwise.leg_desc
  exact fun hu _ => X.unit_natural hu _ _

variable {a b : K} {p : y ⟶ a} {q : y ⟶ b} {f : F.obj x ⟶ y}

def splitLeg (c : Cuts p q) (hf : Active f) :
    X.obj x ⟶ Pointwise.obj N a ⊗ Pointwise.obj N b :=
  let S : h.LiftedProjection hf c.fst := default
  let T : h.LiftedProjection hf c.snd := default
  X.split (S.cuts T c) ≫ (Pointwise.leg N S.active ⊗ₘ Pointwise.leg N T.active)

lemma splitLeg_eq (c : Cuts p q) (hf : Active f)
    (S : h.LiftedProjection hf c.fst) (T : h.LiftedProjection hf c.snd) :
    Pointwise.splitLeg N c hf =
      X.split (S.cuts T c) ≫ (Pointwise.leg N S.active ⊗ₘ Pointwise.leg N T.active) := by
  rw [Subsingleton.elim S default, Subsingleton.elim T default]; rfl

lemma splitLeg_natural (c : Cuts p q) {w : J} {u : w ⟶ x} (hu : Active u) (hf : Active f) :
    X.map hu ≫ Pointwise.splitLeg N c hf = Pointwise.splitLeg N c ((h.active hu).comp hf) := by
  let S : h.LiftedProjection hf c.fst := default
  let T : h.LiftedProjection hf c.snd := default
  let L : (PreservesSlots.id J).LiftedProjection hu S.good := default
  let R : (PreservesSlots.id J).LiftedProjection hu T.good := default
  rw [Pointwise.splitLeg_eq N c hf S T, X.natural_assoc (L.cuts R (S.cuts T c))
    _ hu L.active R.active L.w.symm R.w.symm, tensorHom_comp_tensorHom,
    Pointwise.legPre, Pointwise.legPre]
  exact (Pointwise.splitLeg_eq N c _ (pre S L) (pre T R)).symm

def split (c : Cuts p q) : Pointwise.obj N y ⟶ Pointwise.obj N a ⊗ Pointwise.obj N b :=
  Pointwise.desc N (Pointwise.splitLeg N c) (Pointwise.splitLeg_natural N c)

@[reassoc]
lemma leg_split (c : Cuts p q) (hf : Active f)
    (S : h.LiftedProjection hf c.fst) (T : h.LiftedProjection hf c.snd) :
    Pointwise.leg N hf ≫ Pointwise.split N c =
      X.split (S.cuts T c) ≫ (Pointwise.leg N S.active ⊗ₘ Pointwise.leg N T.active) := by
  exact (Pointwise.leg_desc N (Pointwise.splitLeg N c) (Pointwise.splitLeg_natural N c) hf).trans
    (Pointwise.splitLeg_eq N c hf S T)

lemma coassoc {d ab bd : K} {i : y ⟶ ab} {j : y ⟶ bd}
    {l : y ⟶ a} {r : y ⟶ d}
    {u : ab ⟶ a} {v : ab ⟶ b} {s : bd ⟶ b} {t : bd ⟶ d}
    (c : Cuts u v) (e : Cuts s t) (A : Cuts i r) (B : Cuts l j)
    (e₁ : i ≫ u = l) (e₂ : i ≫ v = j ≫ s) (e₃ : j ≫ t = r) :
    Pointwise.split N A ≫ Pointwise.split N c ▷ _ ≫ (α_ _ _ _).hom =
      Pointwise.split N B ≫ _ ◁ Pointwise.split N e := by
  refine Pointwise.hom_ext N (fun hf => ?_)

  let I : h.LiftedProjection hf A.fst := default
  let R : h.LiftedProjection hf A.snd := default
  let L : h.LiftedProjection hf B.fst := default
  let M : h.LiftedProjection hf (proj_comp B.snd e.fst) := default
  let P : h.LiftedProjection hf B.snd := default
  let U := I.quotient L c.fst e₁
  let V := I.quotient M c.snd e₂
  let S := P.quotient M e.fst rfl
  let T := P.quotient R e.snd e₃
  erw [leg_split_assoc N A hf I R,
    tensorHom_comp_whiskerRight_assoc,
    Pointwise.leg_split N c I.active U V,
    ← whiskerRight_comp_tensorHom, assoc, associator_naturality,
    X.coassoc_assoc (U.cuts V c) (S.cuts T e) (I.cuts R A) (L.cuts P B)
      (I.projection_factor L e₁)
      ((I.projection_factor M e₂).trans (P.projection_factor M rfl).symm)
      (P.projection_factor R e₃),
    whiskerLeft_comp_tensorHom,
    leg_split_assoc N B hf L P,
    tensorHom_comp_whiskerLeft, Pointwise.leg_split N e P.active S T]

def unnormalized : Unnormalized K C where
  obj := Pointwise.obj N
  map := Pointwise.map N
  map_id y := (Pointwise.base N).map_id ⟨y⟩
  map_comp {x y z f g} hf hg :=
    (Pointwise.base N).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) ⟨f, hf⟩ ⟨g, hg⟩
  unit := Pointwise.unit N
  unit_natural _ _ _ := Pointwise.hom_ext N (fun hf => by rw [legPost_assoc, Pointwise.leg_unit, Pointwise.leg_unit])
  split := Pointwise.split N
  natural c c' hg hl hr el er := Pointwise.hom_ext N (fun hf => by
    let S : h.LiftedProjection hf c.fst := default
    let T : h.LiftedProjection hf c.snd := default
    rw [legPost_assoc, leg_split_assoc N c hf S T, tensorHom_comp_tensorHom,
      Pointwise.legPost, Pointwise.legPost]
    exact Pointwise.leg_split N c' _ (post S hg c'.fst hl el) (post T hg c'.snd hr er))
  flip c := Pointwise.hom_ext N (fun hf => by
    let S : h.LiftedProjection hf c.fst := default
    let T : h.LiftedProjection hf c.snd := default
    rw [leg_split_assoc N c hf S T, Pointwise.leg_split N c.flip hf T S,
      BraidedCategory.braiding_naturality, ← assoc, ← X.flip])
  cons {_ _ p q} c eq he := Pointwise.hom_ext N (fun hf => by
    subst q
    let S : h.LiftedProjection hf c.fst := default
    let T := PreservesSlots.LiftedProjection.id h hf
    erw [leg_split_assoc N c hf S T, tensorHom_comp_whiskerRight, Pointwise.leg_unit,
      leftUnitor_inv_naturality, ← X.cons (S.cuts T c) rfl (S.obj_empty he),
      assoc, tensorHom_def]
    rfl)
  coassoc := Pointwise.coassoc N

def Normalized : Prop := ∀ ⦃y : K⦄ (e : IsEmpty (Slot y)), IsIso (N.unit e)

def result (t : N.Normalized) : SplitDiagram K C := N.unnormalized.recover (fun e => t e)

def extensionUnit (t : N.Normalized) : X ⟶ h.pullObj (N.result t) where
  app x := N.inclusion.app ⟨x⟩
  natural {x y _} hf := N.inclusion.naturality (show (⟨x⟩ : ActiveCat J) ⟶ ⟨y⟩ from ⟨_, hf⟩)
  unit {x} e := by
    change N.inclusion.app _ ≫ N.unit (h.blank x e) = _
    rw [← leg_id, Pointwise.leg_unit]
  split c := by
    change N.inclusion.app _ ≫ N.split (h.cuts c) = _
    rw [← leg_id, Pointwise.leg_split N _ _ (identityLift h c.fst) (identityLift h c.snd)]
    erw [leg_id, leg_id]
    rfl

lemma normalized_of_iso [h.activeCat.EssSurj] [IsIso N.inclusion] : N.Normalized := by
  intro y e
  obtain ⟨⟨x⟩, ⟨i⟩⟩ := EssSurj.mem_essImage (F := h.activeCat) ⟨y⟩
  have a : IsIso (N.leg i.hom.active) :=
    inferInstanceAs (IsIso (N.inclusion.app ⟨x⟩ ≫ N.base.map i.hom))
  have b : IsIso (N.leg i.hom.active ≫ N.unit e) := by rw [Pointwise.leg_unit]; infer_instance
  exact IsIso.of_isIso_comp_left (N.leg i.hom.active) _

end Pointwise
end SplitExtension

namespace PreservesSlots
open SplitExtension

section

variable {Y Z : SplitDiagram K C}

/-- Tight, essentially surjective testing of `SplitDiagram`-compatibility. -/
lemma splitDiagram_lift [h.activeCat.EssSurj] (α : Y.activeCat ⟶ Z.activeCat)
    (f : h.pullObj Y ⟶ h.pullObj Z)
    (eq : ∀ x : J, α.app ⟨F.obj x⟩ = f.app x) :
    ∃ g : Y ⟶ Z, ∀ y : K, g.app y = α.app ⟨y⟩ := by
  refine ⟨⟨_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x y _ hf
    exact α.naturality (show (⟨x⟩ : ActiveCat K) ⟶ ⟨y⟩ from ⟨_, hf⟩)
  · intro y e
    obtain ⟨⟨x⟩, ⟨i⟩⟩ := EssSurj.mem_essImage (F := h.activeCat) ⟨y⟩
    have a := ActiveLan.blank h i.hom.active e
    erw [← cancel_epi (Y.activeCat.map i.hom), α.naturality_assoc, eq,
      Z.unit_natural i.hom.active (h.blank _ a), Y.unit_natural i.hom.active (h.blank _ a)]
    exact f.unit a
  · intro y a b _ _ c
    obtain ⟨⟨x⟩, ⟨i⟩⟩ := EssSurj.mem_essImage (F := h.activeCat) ⟨y⟩
    let hf : Active (show F.obj x ⟶ y from i.hom.underlying) := i.hom.active
    let S : h.LiftedProjection hf c.fst := default
    let T : h.LiftedProjection hf c.snd := default

    erw [← cancel_epi (Y.activeCat.map i.hom), α.naturality_assoc, eq,
      Z.natural (h.cuts (S.cuts T c)) _ hf S.active T.active S.w.symm T.w.symm,
      Y.natural_assoc (h.cuts (S.cuts T c)) _ hf S.active T.active S.w.symm T.w.symm,
      f.split_assoc (S.cuts T c),
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← eq, ← eq,
      α.naturality (show (⟨F.obj S.obj⟩ : ActiveCat K) ⟶ ⟨a⟩ from ⟨_, S.active⟩),
      α.naturality (show (⟨F.obj T.obj⟩ : ActiveCat K) ⟶ ⟨b⟩ from ⟨_, T.active⟩)]
    rfl

end

variable (C)

def fullLocalization (W : MorphismProperty (ActiveCat J)) [h.activeCat.IsLocalization W] :
    (h.pull C).FullyFaithful :=
  let e := Localization.fullyFaithfulWhiskeringLeft h.activeCat W C
  haveI := Localization.essSurj h.activeCat W
  letI : (h.pull C).Full := by
    constructor
    intro Y Z f
    let α : Y.activeCat ⟶ Z.activeCat := e.preimage ((SplitDiagram.forget J C).map f)
    have eq (x) : α.app ⟨F.obj x⟩ = f.app x :=
      NatTrans.congr_app (e.map_preimage _) ⟨x⟩
    obtain ⟨g, eg⟩ := h.splitDiagram_lift α f eq
    exact ⟨g, SplitDiagram.Hom.ext (funext (fun x => (eg _).trans (eq x)))⟩
  letI : (h.pull C).Faithful := by
    constructor
    intro Y Z f g he
    have ee : (SplitDiagram.forget K C).map f = (SplitDiagram.forget K C).map g :=
      e.map_injective (congrArg (SplitDiagram.forget J C).map he)
    exact SplitDiagram.Hom.ext (funext (fun y => NatTrans.congr_app ee ⟨y⟩))
  FullyFaithful.ofFullyFaithful _

variable {C}
variable (W : MorphismProperty (ActiveCat J)) [h.activeCat.IsLocalization W] {X}

def localizationExtension {Y : ActiveCat K ⥤ C} (α : X.activeCat ⟶ h.activeCat ⋙ Y) [IsIso α] :
    Pointwise h X :=
  ⟨Y, α, isPointwiseLeftKanExtensionOfIsoOfIsLocalization W (asIso α)⟩

lemma descends {Y : ActiveCat K ⥤ C} (α : X.activeCat ⟶ h.activeCat ⋙ Y) [IsIso α] :
    (h.localizationExtension W α).Normalized :=
  have := Localization.essSurj h.activeCat W
  have : IsIso (h.localizationExtension W α).inclusion := inferInstanceAs (IsIso α)
  Pointwise.normalized_of_iso _

lemma localization_exists (hx : W.IsInvertedBy X.activeCat) :
    ∃ Y, Nonempty (X ≅ h.pullObj Y) := by
  let α := (Localization.fac X.activeCat hx h.activeCat).symm
  let N := h.localizationExtension W α.hom
  let f := N.extensionUnit (h.descends W α.hom)
  have : IsIso f := SplitDiagram.iso_of_iso_activeCat _ (inferInstanceAs (IsIso α.hom))
  exact ⟨_, ⟨asIso f⟩⟩

lemma localization_pull (Y : SplitDiagram K C) :
    W.IsInvertedBy (h.pullObj Y).activeCat :=
  fun _ _ f hf =>
    have := Localization.inverts h.activeCat W f hf
    inferInstanceAs (IsIso (Y.activeCat.map (h.activeCat.map f)))

end PreservesSlots

end

end OAI.CategoryTheory.DG
