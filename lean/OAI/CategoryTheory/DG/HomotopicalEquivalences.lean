import OAI.CategoryTheory.DG.DerivedTensor
import OAI.CategoryTheory.DG.ZigzagEquivalence

/-!
Equivalences preserving and reflecting weak equivalences restrict to invariant subcategories. A
homotopical involution preserves homotopy colimit comparisons.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.FullSubcat
open _root_.CategoryTheory

lemma map_isEquivalence
    {C D : Type*} [Category* C] [Category* D] [Relative C] [Relative D]
    {P : ObjectProperty C} {Q : ObjectProperty D}
    (F : C ⥤ D) [F.IsEquivalence]
    (we : ∀ {X Y} (f : X ⟶ Y), WeakEq (F.map f) ↔ WeakEq f)
    (q : WeakEqInvariant Q) (h : ∀ X, Q (F.obj X) ↔ P X) :
    (map (P := P) (Q := Q) F (fun _ _ _ => (we _).mpr)
      (fun _ => (h _).mpr)).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f g e
    exact hom_ext (F.map_injective (congrArg Hom.val e))
  · intro X Y f
    obtain ⟨g, hg⟩ := F.map_surjective f.val
    have w : WeakEq g := (we g).mp (hg.symm ▸ f.prop)
    exact ⟨⟨g, w⟩, hom_ext hg⟩
  · intro Y
    let i := F.objObjPreimageIso Y.val
    exact ⟨⟨_, (h _).mp ((q (WeakEq.iso i.hom)).mpr Y.prop)⟩, ⟨isoMk i⟩⟩

lemma zigzagEquivalence_map_equiv_pre
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Relative C] [Relative D] [Relative E]
    {P : ObjectProperty C} {Q : ObjectProperty D} {R : ObjectProperty E}
    (F : C ⥤ D) [F.IsEquivalence]
    (we : ∀ {X Y} (f : X ⟶ Y), WeakEq (F.map f) ↔ WeakEq f)
    (q : WeakEqInvariant Q) (h : ∀ X, Q (F.obj X) ↔ P X)
    (G : D ⥤ E) {w : Homotopical G} {s : ∀ X, Q X → R (G.obj X)}
    (wg : ZigzagEquivalence (map G w s))
    (H : C ⥤ E) (e : F ⋙ G = H) (v : Homotopical H)
    (t : ∀ X, P X → R (H.obj X)) :
    ZigzagEquivalence (map H v t) := by
  let A := map (P := P) (Q := Q) F (fun _ _ _ => (we _).mpr) (fun _ => (h _).mpr)
  have : A.IsEquivalence := map_isEquivalence F we q h
  cases e
  exact (ZigzagEquivalence.equivalence A).comp wg

end CategoryTheory.DG.FullSubcat

namespace CategoryTheory.DG.Homotopical

open _root_.CategoryTheory Category Functor
variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable {C : Type*} [Category* C] [Relative C]
variable {F : C ⥤ C} (d : Homotopical F) (i : 𝟭 C ≅ F ⋙ F)
variable {X Y : I ⥤ C}

private abbrev twiceIso (X : I ⥤ C) :
    Ho.of X ≅ Ho.of ((X ⋙ F) ⋙ F) :=
  @asIso _ _ _ _ (ho (whiskerLeft X i.hom)) (WeakEq.iso _).isIso

private lemma twice_square (f : DerivedHom X Y) :
    f ≫ (twiceIso i Y).hom =
      (twiceIso i X).hom ≫ d.post (d.post f) := by
  apply HoAction.natural .refl (d.post.trans d.post) (fun Z => (twiceIso i Z).hom) _ f
  intro A B g
  change ho g ≫ ho (whiskerLeft B i.hom) = ho (whiskerLeft A i.hom) ≫ d.post (d.post (ho g))
  rw [post_ho, post_ho, ← ho_comp, ← ho_comp]
  exact congrArg ho (NatTrans.ext <| funext fun x => i.hom.naturality (g.app x))

include i

private lemma twice_bij :
    Function.Bijective (fun f : DerivedHom X Y => d.post (d.post f)) := by
  have h : (fun f : DerivedHom X Y => d.post (d.post f)) =
      ⇑((twiceIso i X).homCongr (twiceIso i Y)) :=
    funext (fun f => by
      rw [Iso.homCongr_apply, twice_square d i f, Iso.inv_hom_id_assoc])
  exact h.symm ▸ ((twiceIso i X).homCongr (twiceIso i Y)).bijective

lemma bij_post :
    Function.Bijective (fun f : DerivedHom X Y => d.post f) := by
  constructor
  · intro f g e
    exact (twice_bij d i).1 (congrArg (fun t => d.post t) e)
  · intro y
    obtain ⟨x, e⟩ := (twice_bij d i (X := X) (Y := Y)).2 (d.post y)
    exact ⟨x, (twice_bij d i).1 (congrArg (fun t => d.post t) e)⟩

private lemma twice_cocone_bij (X : I ⥤ C) (a : C) :
    Function.Bijective (d.mapCocone (X := X) (y := a)) := by
  unfold mapCocone
  have : IsIso (ho (constComp I a F).hom) := (WeakEq.iso _).isIso
  exact ((asIso (ho (constComp I a F).hom)).homToEquiv (Z := Ho.of (X ⋙ F))).bijective.comp
    (bij_post d i)

theorem hocolimEquiv_flip {Z : J ⥤ C} (u : I ⥤ J) {f : DerivedHom X (u ⋙ Z)}
    (w : HocolimEquiv u f) : HocolimEquiv u (Y := Z ⋙ F) (d.post f) := by
  have e : f ≫ res u (twiceIso i Z).hom =
      (twiceIso i X).hom ≫ d.post (d.post f) := by
    change _ ≫ res u (ho _) = _
    rw [res_ho]
    exact twice_square d i f
  have w2 : HocolimEquiv u (Y := Z ⋙ F ⋙ F) (d.post (d.post f)) := by
    erw [← HocolimEquiv.pre_iff u _ (twiceIso i X).hom, ← e, HocolimEquiv.post_iff]
    exact w
  intro c
  rw [← (twice_cocone_bij d i (X ⋙ F) c).of_comp_iff']
  have square : d.mapCocone ∘ HocolimEquiv.pull u (Y := Z ⋙ F) (A := c) (d.post f) =
      HocolimEquiv.pull u (Y := Z ⋙ F ⋙ F) (d.post (d.post f)) ∘ d.mapCocone :=
    funext (d.mapCocone_pull u (Y := Z ⋙ F) (d.post f))
  rw [square]
  exact (w2 _).comp (twice_cocone_bij d i _ _)

end CategoryTheory.DG.Homotopical

end

end OAI
