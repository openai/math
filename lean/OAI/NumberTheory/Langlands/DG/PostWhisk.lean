module

public import OAI.NumberTheory.Langlands.DG.Whisk
import OAI.NumberTheory.Langlands.DG.PostAssoc

/-!
# Postcomposing enhanced transformations

Whiskering compatibilities for applying the post construction to
morphisms in enhanced functor categories.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {A C D : DGCat.{0}} {F G H : Enh C D}

/-- A transformation of enhanced functors induces one on diagrams. -/
def post2 (K : Shape) (f : F ⟶ G) : F.post K ⟶ G.post K :=
  Aligned.adjust ((postFunctor K C D).h.map f) rfl rfl

lemma post2_aligned (K : Shape) (f : F ⟶ G) :
    Aligned (post2 K f) ((postFunctor K C D).h.map f) :=
  Aligned.adj _ _ _

lemma post2_id (K : Shape) (F : Enh C D) : post2 K (𝟙 F) = 𝟙 (F.post K) := by
  apply Aligned.eq
  exact (post2_aligned ..).trans ((.of_eq (CategoryTheory.Functor.map_id ..) : Aligned _ _).trans (.id rfl))

lemma post2_comp (K : Shape) (u : F ⟶ G) (v : G ⟶ H) :
    post2 K (u ≫ v) = post2 K u ≫ post2 K v := by
  apply Aligned.eq
  refine (post2_aligned ..).trans ((Aligned.of_eq (Functor.map_comp ..)).trans ?_)
  exact ((post2_aligned ..).comp (post2_aligned ..)).symm

lemma post2_add (K : Shape) (u v : F ⟶ G) :
    post2 K (u + v) = post2 K u + post2 K v := by
  apply Aligned.eq
  refine (post2_aligned ..).trans ((Aligned.of_eq (Functor.map_add ..)).trans ?_)
  exact ((post2_aligned ..).add (post2_aligned ..)).symm

lemma Aligned.post₂ {F' G' : Enh C D} {u : F ⟶ G} {u' : F' ⟶ G'}
    (K : Shape) (h : Aligned u u') : Aligned (post2 K u) (post2 K u') := by
  cases h; constructor

instance (K : Shape) (u : F ⟶ G) [IsIso u] : IsIso (post2 K u) :=
  ⟨post2 K (inv u), by rw [← post2_comp, IsIso.hom_inv_id, post2_id],
    by rw [← post2_comp, IsIso.inv_hom_id, post2_id]⟩

lemma atV_post2 {K : Shape} (f : F ⟶ G) (x : Diag K C) :
    atV (post2 K f) x = preMap x f := by
  apply Aligned.eq
  exact ((post2_aligned ..).vertex x).trans
    ((Aligned.of_eq (atV_postFunctor f x)).trans (preMap_aligned ..).symm)

variable (K : Shape)

section
attribute [local irreducible] Strict.h DGCat.Obj.h
lemma post2_preMap (f : F ⟶ G) (x : Enh A C) :
    Aligned (post2 K (preMap x f)) (preMap (x.post K) (post2 K f)) := by
  have h : (postFunctor K A D).comp (x.pre D) =
      ((x.post K).pre _).comp (postFunctor K C D) := by
    rw [pre_postFunctor, Family.comp, DGCat.Obj.uncurry_post,
      DGCat.Obj.comp_pre, postFunctor_family, Family.comp, Strict.comp_assoc]
  let l := (post2_aligned K (preMap x f)).trans ((preMap_aligned x f).map _)
  let r := (preMap_aligned (x.post K) (post2 K f)).trans ((post2_aligned K f).map _)
  let l' := l.trans (Aligned.comp_strict _ _ f).symm
  let r' := r.trans (Aligned.comp_strict _ _ f).symm
  exact l'.trans ((Aligned.strict h f).trans r'.symm)
end

private lemma Strict.hAligned {s : Strict C D} (t : Strict D C)
    (h : t.comp s = .id C) {x y x' y' : C.Obj} {a : x ⟶ y} {b : x' ⟶ y'}
    (ab : Aligned (s.h.map a) (s.h.map b)) : Aligned a b := by
  have back {x y : C.Obj} (a : x ⟶ y) : Aligned a (t.h.map (s.h.map a)) :=
    ((Aligned.comp_strict ..).symm.trans <| (Aligned.strict h a).trans
      (.of_eq (Strict.id_h_map ..))).symm
  exact (back a).trans ((ab.map t.h).trans (back b).symm)

private lemma uncurryPostComp (L : Shape) (F : Enh C D) :
    (uncurry L K D).enh.comp ((F.post K).post L) =
      (F.post (L.tensor K)).comp (uncurry L K C).enh :=
  by rw [Strict.enh_comp, DGCat.Obj.post_uncurry_post]

private lemma as_enh (x : Strict C D) {i j : C.Obj} (f : i ⟶ j) :
    Aligned (x.h.map f) (x.enh.h.map f) :=
  (.of_eq (Strict.enh_h_map ..).symm)

attribute [local irreducible] Strict.h DGCat.Obj.h

private lemma uncurryPostMap (L : Shape) (F : Enh C D) {x y : Diag L (K ⤇ C)} (f : x ⟶ y) :
    Aligned ((uncurry L K D).h.map (postMap (F.post K) f))
      (postMap F ((uncurry L K C).h.map f)) := by
  refine (as_enh ..).trans <| ((postMap_aligned ..).map _).trans <|
    (Aligned.comp_enh ..).symm.trans <| (Aligned.enh (uncurryPostComp K L F) f).trans ?_
  exact (Aligned.comp_enh ..).trans (((postMap_aligned ..).trans ((as_enh ..).map _)).symm)

private def walk (K : Shape) (A : DGCat.{0}) : Diag ((K ⤇ A).bar.tensor K) A :=
  (uncurry _ _ _).obj (K ⤇ A).eta

private lemma uncurryPost2 (f : F ⟶ G) :
    Aligned ((uncurry _ _ _).h.map (post2 K f)) (preMap (walk K C) f) := by
  have h : (uncurry _ _ _).comp (postFunctor K C D) = (walk K C).pre D := by
    rw [postFunctor_family, Family.uncurry_comp]
    rfl
  exact ((post2_aligned ..).map _).trans ((Aligned.comp_strict ..).symm.trans
    ((Aligned.strict h f).trans (preMap_aligned ..).symm))

lemma post2_postMap (S : Enh D A) (f : F ⟶ G) :
    Aligned (post2 K (postMap S f)) (postMap (S.post K) (post2 K f)) := by
  apply Strict.hAligned (curry _ K A) (curry_uncurry ..)
  exact (uncurryPost2 ..).trans ((preMap_postMap ..).trans
    (((uncurryPost2 ..).post _).symm.trans (uncurryPostMap ..).symm))

end OAI.NumberTheory.Langlands.DG
