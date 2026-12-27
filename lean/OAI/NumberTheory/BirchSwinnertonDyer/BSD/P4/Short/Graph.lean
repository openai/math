module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# Naturality via diagrams

A quiver, abelian categories at its vertices, exact functors along edges.
The category of representations is abelian with exact evaluations
detecting exactness. We will work in this category to ensure
naturality of operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Short

universe v u w z

structure Shape where
  V : Type w
  E : Type z
  src : E → V
  tgt : E → V

/-- Quiver with categories and functors. -/
structure Graph (S : Shape) where
  C : S.V → Type u
  [cat : ∀ i, Category.{v} (C i)]
  [ab : ∀ i, Abelian (C i)]
  map : ∀ (e : S.E), C (S.src e) ⥤ C (S.tgt e)
  [left : ∀ (e : S.E), PreservesFiniteLimits (map e)]
  [right : ∀ (e : S.E), PreservesFiniteColimits (map e)]

namespace Graph

attribute [instance] cat ab left right

variable {S : Shape} (G : Graph S)

instance (e : S.E) : (G.map e).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Diagram in the categories. -/
structure Rep where
  val : ∀ i, G.C i
  act : ∀ (e : S.E), (G.map e).obj (val (S.src e)) ⟶ val (S.tgt e)

namespace Rep
variable {G} {X Y Z : G.Rep}

@[ext]
structure Hom (X Y : G.Rep) where
  app : ∀ i, X.val i ⟶ Y.val i
  naturality : ∀ (e : S.E),
    (G.map e).map (app (S.src e)) ≫ Y.act e = X.act e ≫ app (S.tgt e)

attribute [reassoc] Hom.naturality


instance : Category G.Rep where
  Hom := Hom
  id X := ⟨fun _ => 𝟙 _, by simp⟩
  comp f g := ⟨fun i => f.app i ≫ g.app i, fun e => by
    simp [g.naturality, f.naturality_assoc]⟩
  id_comp := by intros; ext; simp
  comp_id := by intros; ext; simp
  assoc := by intros; ext; simp

@[simp] theorem id_app (X : G.Rep) (i) : Hom.app (𝟙 X) i = 𝟙 _ := rfl

@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    (f ≫ g).app i = f.app i ≫ g.app i := rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ i, f.app i = g.app i) : f = g :=
  Hom.ext (funext h)

instance : Zero (X ⟶ Y) where zero := ⟨fun _ => 0, by simp⟩

instance : Add (X ⟶ Y) where
  add f g := ⟨fun i => f.app i + g.app i, by simp [f.naturality, g.naturality]⟩

instance : Neg (X ⟶ Y) where
  neg f := ⟨fun i => - f.app i, by simp [f.naturality]⟩

@[simp] theorem zero_app (i) : (0 : X ⟶ Y).app i = 0 := rfl
@[simp] theorem add_app (f g : X ⟶ Y) (i) : (f + g).app i = f.app i + g.app i := rfl
@[simp] theorem neg_app (f : X ⟶ Y) (i) : (-f).app i = - f.app i := rfl

instance : Preadditive G.Rep where
  homGroup _ _ := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := by intros; ext; simp [add_assoc]
    zero_add := by intros; ext; simp
    add_zero := by intros; ext; simp
    add_comm := by intros; ext; simp [add_comm]
    neg_add_cancel := by intros; ext; simp
  }
  add_comp := by intros; ext; simp
  comp_add := by intros; ext; simp

end Rep

@[simps!]
def eval (i : S.V) : G.Rep ⥤ G.C i where
  obj X := X.val i
  map f := f.app i

instance (i : S.V) : (G.eval i).Additive where

namespace Rep
variable {G} {X Y Z : G.Rep}

theorem isIso (f : X ⟶ Y) (h : ∀ i, IsIso (f.app i)) : IsIso f := by
  let g : Y ⟶ X := ⟨fun i => inv (f.app i), fun e => by
    rw [← cancel_epi ((G.map e).map (f.app (S.src e)))]
    simp [f.naturality_assoc]⟩
  exact ⟨g, by ext; simp [g], by ext; simp [g]⟩


set_option backward.isDefEq.respectTransparency false in
theorem cone_exists {J : Type} [SmallCategory J] [FinCategory J] (F : J ⥤ G.Rep) :
    ∃ c : Cone F, Nonempty (IsLimit c) ∧
      ∀ i, Nonempty (IsLimit ((G.eval i).mapCone c)) := by
  let c (i) := limit.cone (F ⋙ G.eval i)
  let h (i) : IsLimit (c i) := limit.isLimit _
  let d (e : S.E) : Cone (F ⋙ G.eval (S.tgt e)) :=
    { pt := (G.map e).obj (c (S.src e)).pt
      π := {
        app := fun k => (G.map e).map ((c (S.src e)).π.app k) ≫ (F.obj k).act e
        naturality := fun k k' f => by
          refine (Category.id_comp _).trans ?_
          rw [Category.assoc]
          change _ = _ ≫ _ ≫ (F.map f).app _
          rw [← (F.map f).naturality, ← Functor.map_comp_assoc]
          rw [show (F.map f).app (S.src e) = (F ⋙ G.eval (S.src e)).map f from rfl, (c (S.src e)).w] } }
  let p : G.Rep := ⟨fun i => (c i).pt, fun e => (h (S.tgt e)).lift (d e)⟩
  let t : Cone F :=
    { pt := p
      π := {
        app := fun k => ⟨fun i => (c i).π.app k, fun e => ((h (S.tgt e)).fac (d e) k).symm⟩
        naturality := fun k k' f => by
          refine (Category.id_comp _).trans ?_
          ext i
          exact ((c i).w f).symm } }
  refine ⟨t, ⟨?_⟩, fun i => ⟨h i⟩⟩

  refine {
    lift := fun s =>
      ⟨fun i => (h i).lift ((G.eval i).mapCone s), fun e => by
        apply (h (S.tgt e)).hom_ext; intro k
        change (_ ≫ (h (S.tgt e)).lift (d e)) ≫ _ = _
        rw [Category.assoc, Category.assoc, (h (S.tgt e)).fac, (h (S.tgt e)).fac]
        change _ ≫ (G.map e).map ((c (S.src e)).π.app k) ≫ _ = _
        rw [← Functor.map_comp_assoc, (h (S.src e)).fac]
        exact (s.π.app k).naturality e⟩
    fac := fun s k => by
      ext i
      exact (h i).fac ((G.eval i).mapCone s) k
    uniq := fun s f hf => by
      ext i
      apply (h i).uniq ((G.eval i).mapCone s)
      intro k
      exact congrArg (Hom.app · i) (hf k) }

instance : HasFiniteLimits G.Rep where
  out _ _ _ := ⟨fun F => by
    obtain ⟨c,⟨h⟩,_⟩ := cone_exists F
    exact ⟨c,h⟩⟩

instance (i : S.V) : PreservesFiniteLimits (G.eval i) where
  preservesFiniteLimits _ _ _ := ⟨fun {F} => by
    obtain ⟨c,⟨h⟩,hc⟩ := cone_exists F
    exact preservesLimit_of_preserves_limit_cone h (hc i).some⟩


set_option backward.isDefEq.respectTransparency false in
theorem cocone_exists {J : Type} [SmallCategory J] [FinCategory J] (F : J ⥤ G.Rep) :
    ∃ c : Cocone F, Nonempty (IsColimit c) ∧
      ∀ i, Nonempty (IsColimit ((G.eval i).mapCocone c)) := by
  let c (i) := colimit.cocone (F ⋙ G.eval i)
  let h (i) : IsColimit (c i) := colimit.isColimit _
  let d (e : S.E) : Cocone ((F ⋙ G.eval (S.src e)) ⋙ G.map e) :=
    { pt := (c (S.tgt e)).pt
      ι := {
        app := fun k => (F.obj k).act e ≫ (c (S.tgt e)).ι.app k
        naturality := fun k k' f => by
          refine Eq.trans ?_ (Category.comp_id _).symm
          change (G.map e).map ((F.map f).app (S.src e)) ≫ _ ≫ _ = _
          rw [(F.map f).naturality_assoc]
          rw [show (F.map f).app (S.tgt e) = (F ⋙ G.eval (S.tgt e)).map f from rfl, (c (S.tgt e)).w] } }
  let he (e : S.E) := isColimitOfPreserves (G.map e) (h (S.src e))
  let p : G.Rep := ⟨fun i => (c i).pt, fun e => (he e).desc (d e)⟩
  let t : Cocone F :=
    { pt := p
      ι := {
        app := fun k => ⟨fun i => (c i).ι.app k, fun e => (he e).fac (d e) k⟩
        naturality := fun k k' f => by
          refine Eq.trans ?_ (Category.comp_id _).symm
          ext i
          exact (c i).w f } }
  refine ⟨t,⟨?_⟩,fun i => ⟨h i⟩⟩

  refine {
    desc := fun s =>
      ⟨fun i => (h i).desc ((G.eval i).mapCocone s), fun e => by
        apply (he e).hom_ext; intro k
        change _ = _ ≫ (he e).desc (d e) ≫ _
        rw [(he e).fac_assoc]
        change (G.map e).map ((c (S.src e)).ι.app k) ≫ _ = (_ ≫ (c (S.tgt e)).ι.app k) ≫ _
        rw [← Functor.map_comp_assoc, (h (S.src e)).fac, Category.assoc, (h (S.tgt e)).fac]
        exact (s.ι.app k).naturality e⟩
    fac := fun s k => by
      ext i
      exact (h i).fac ((G.eval i).mapCocone s) k
    uniq := fun s f hf => by
      ext i
      apply (h i).uniq ((G.eval i).mapCocone s)
      intro k
      exact congrArg (Hom.app · i) (hf k) }

instance : HasFiniteColimits G.Rep where
  out _ _ _ := ⟨fun F => by
    obtain ⟨c,⟨h⟩,_⟩ := cocone_exists F
    exact ⟨c,h⟩⟩

instance (i : S.V) : PreservesFiniteColimits (G.eval i) where
  preservesFiniteColimits _ _ _ := ⟨fun {F} => by
    obtain ⟨c,⟨h⟩,hc⟩ := cocone_exists F
    exact preservesColimit_of_preserves_colimit_cocone h (hc i).some⟩


instance coimageIso (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
  apply isIso; intro i
  exact (Arrow.isIso_iff_isIso_of_isIso
    (Abelian.PreservesCoimageImageComparison.iso (G.eval i) f).hom).mpr inferInstance

instance : Abelian G.Rep := Abelian.ofCoimageImageComparisonIsIso

theorem mono (f : X ⟶ Y) (h : ∀ i, Mono (f.app i)) : Mono f :=
  ⟨fun _ _ e => hom_ext fun i => (cancel_mono (f.app i)).mp (congrArg (Hom.app · i) e)⟩

theorem epi (f : X ⟶ Y) (h : ∀ i, Epi (f.app i)) : Epi f :=
  ⟨fun _ _ e => hom_ext fun i => (cancel_epi (f.app i)).mp (congrArg (Hom.app · i) e)⟩


theorem isZero (h : ∀ i, IsZero (X.val i)) : IsZero X :=
  (IsZero.iff_id_eq_zero _).mpr (hom_ext fun i => (h i).eq_of_src _ _)

theorem exactPair (f : X ⟶ Y) (g : Y ⟶ Z) (h : ∀ i, ExactPair (f.app i) (g.app i)) :
    ExactPair f g := by
  have w : f ≫ g = 0 := hom_ext fun i => (h i).zero
  let S := ShortComplex.mk f g w
  refine ⟨w,(ShortComplex.exact_iff_isZero_homology S).mpr (isZero fun i => ?_)⟩
  have e : IsZero (S.map (G.eval i)).homology :=
    (ShortComplex.exact_iff_isZero_homology _).mp (h i).exact
  exact e.of_iso (S.mapHomologyIso (G.eval i)).symm

theorem ses (f : X ⟶ Y) (g : Y ⟶ Z) (h : ∀ i, IsSES (f.app i) (g.app i)) :
    IsSES f g :=
  ⟨exactPair f g fun i => (h i).toExactPair,
    mono f fun i => (h i).mono, epi g fun i => (h i).epi⟩

end Rep
end Graph
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
