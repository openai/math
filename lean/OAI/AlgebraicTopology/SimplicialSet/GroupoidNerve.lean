import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.CategoryTheory.Limits.Shapes.End
import OAI.AlgebraicTopology.SimplicialSet.WeakEquivalence

/-!
Transport along a string of invertible arrows gives horn fillers for the nerve of a groupoid.
-/

namespace OAI.AlgebraicTopology.SimplicialSet.Lifting

open _root_.CategoryTheory Simplicial SSet Opposite Limits HomotopicalAlgebra SimplexCategory
noncomputable section
universe u v

open MorphismProperty SSet.modelCategoryQuillen
open scoped Simplicial
namespace GroupoidNerve
variable {C : Type u} [Groupoid.{v} C]

/-! A composable string of isomorphisms defines transport between any two of its vertices. -/
def walk {n : ℕ} (F : ComposableArrows C n) (i j : Fin (n+1)) : F.obj i ⟶ F.obj j :=
 if h : i ≤ j then F.map (homOfLE h) else inv (F.map (homOfLE (le_of_not_ge h)))

lemma walk_le {n : ℕ} (F : ComposableArrows C n) {i j : Fin (n+1)} (h : i ≤ j) :
    walk F i j = F.map (homOfLE h) :=
  dite_eq_left h

lemma walk_self {n : ℕ} (F : ComposableArrows C n) (i : Fin (n+1)) : walk F i i = 𝟙 _ := by
 rw [walk_le _ le_rfl]; exact F.map_id _

lemma walk_sym {n : ℕ} (F : ComposableArrows C n) (i j : Fin (n+1)) :
 walk F i j = inv (walk F j i) := by
 rcases lt_trichotomy i j with k|k|k
 · rw [walk_le _ (le_of_lt k), walk, dite_eq_right (not_le.mpr k), IsIso.inv_inv]
 · subst j; simp [walk_self]
 rw [walk_le _ k.le, walk, dite_eq_right (not_le.mpr k)]

lemma walk_comp {n : ℕ} (F : ComposableArrows C n) (i j k : Fin (n+1)) :
    walk F i j ≫ walk F j k = walk F i k := by
 suffices e : ∀ (i j : Fin (n+1)), walk F i j = walk F i 0 ≫ walk F 0 j by
   rw [e i j, e j k, e i k]
   rw [walk_sym F 0 j, Category.assoc, IsIso.inv_hom_id_assoc]
 intro i j
 by_cases h : i ≤ j
 · rw [walk_sym F i 0]; apply (cancel_epi (walk F 0 i)).mp
   rw [←Category.assoc, IsIso.hom_inv_id, Category.id_comp, walk_le _ h, walk_le _ (Fin.zero_le _),
       walk_le _ (Fin.zero_le _), ← Functor.map_comp]
   rfl
 specialize h
 rw [walk_sym F 0 j]; apply (cancel_mono (walk F j 0)).mp
 rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
 rw [walk_sym F i j]; apply (cancel_epi (walk F j i)).mp
 rw [←Category.assoc, IsIso.hom_inv_id, Category.id_comp]
 rw [walk_sym F j 0, walk_sym F i 0]; apply (cancel_epi (walk F 0 j)).mp
 rw [IsIso.hom_inv_id, ←Category.assoc]
 rw [walk_le _ (le_of_not_ge h), walk_le _ (Fin.zero_le _), ←Functor.map_comp]
 erw [walk_le _ (Fin.zero_le i)]
 exact (IsIso.hom_inv_id _).symm

section
variable {n : ℕ} {i : Fin (n+2)} (f : ∀ (j : Fin (n+2)) (_ : j ≠ i), Δ[n] ⟶ nerve C)
  (e : horn.IsCompatible f)

private def restrictFace {m : ℕ} (j) (hj : j ≠ i) (u : ⦋m⦌ ⟶ ⦋n⦌) := stdSimplex.map u ≫ f j hj

private abbrev faceSimplex (j) (hj : j ≠ i) : ComposableArrows C n := yonedaEquiv (f j hj)

include e in
private lemma restrictFace_eq {m} (u v : ⦋m⦌ ⟶ ⦋n⦌) (j k) (hj : j ≠ i) (hk : k ≠ i)
    (w : u ≫ SimplexCategory.δ j = v ≫ SimplexCategory.δ k) : restrictFace f j hj u =
      restrictFace f k hk v := by
 unfold restrictFace
 rw [←e.ι_desc j hj, ← e.ι_desc k hk, ← Category.assoc, ←Category.assoc]
 congr 1
 apply (cancel_mono Λ[n+1, i].ι).mp
 rw [Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
 change stdSimplex.map u ≫ stdSimplex.map _ = _ ≫ stdSimplex.map _
 rw [←Functor.map_comp, ←Functor.map_comp, w]

include e in
private lemma faceSimplex_eq {m} (j k) (hj : j ≠ i) (hk : k ≠ i) (u v : ⦋m⦌ ⟶ ⦋n⦌)
    (w : u ≫ SimplexCategory.δ j = v ≫ SimplexCategory.δ k) :
    (SimplexCategory.toCat.map u).toFunctor ⋙ faceSimplex f j hj =
      (SimplexCategory.toCat.map v).toFunctor ⋙ faceSimplex f k hk := by
 change (nerve C).map u.op (SSet.yonedaEquiv _) = (nerve C).map v.op (SSet.yonedaEquiv _)
 rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality, show stdSimplex.map u ≫ f j hj =
     _ from restrictFace_eq f e u v j k hj hk w]
 rfl
omit e
private lemma faceSimplex_obj_eq {m} (j k) (hj : j ≠ i) (hk : k ≠ i) (u v : ⦋m⦌ ⟶ ⦋n⦌)
    (E : (SimplexCategory.toCat.map u).toFunctor ⋙ faceSimplex f j hj =
        (SimplexCategory.toCat.map v).toFunctor ⋙ faceSimplex f k hk) (a : Fin (m+1)) :
    (faceSimplex f j hj).obj (u.toOrderHom a) = (faceSimplex f k hk).obj (v.toOrderHom a) :=
      congrArg (fun G => G.obj a) E

lemma walk_restrict {q r : ℕ} (θ : ⦋q⦌ ⟶ ⦋r⦌) (F : ComposableArrows C r) (x y : Fin (q+1)) :
 walk ((SimplexCategory.toCat.map θ).toFunctor ⋙ F) x y = walk F (θ.toOrderHom x)
   (θ.toOrderHom y) := by
 rcases le_total x y with h|h
 · rw [walk_le _ h, walk_le _ (θ.toOrderHom.monotone h)]
   rfl
 rw [walk_sym _ x, walk_le _ h, walk_sym F, walk_le _ (θ.toOrderHom.monotone h)]; rfl

private structure CommonFace {n} (i t : Fin (n+2)) where
 face : Fin (n+2)
 face_ne : face ≠ i
 centerIndex : Fin (n+1)
 vertexIndex : Fin (n+1)
 center_eq : face.succAbove centerIndex = i
 vertex_eq : face.succAbove vertexIndex = t

private lemma CommonFace.nonempty (q : n+2 ≥ 3) (t : Fin (n+2)) : Nonempty (CommonFace i t) := by
 obtain ⟨j, a, b⟩ := Fin.exists_ne_and_ne_of_two_lt i t (by omega)
 obtain ⟨pin, hp⟩ := Fin.exists_succAbove_eq a.symm
 obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq b.symm
 exact ⟨⟨j, a, pin, u, hp, hu⟩⟩
include e
private lemma vertex_eq {t} (P Q : CommonFace i t) :
    (faceSimplex f P.face P.face_ne).obj P.vertexIndex = (faceSimplex f Q.face Q.face_ne).obj
      Q.vertexIndex := by
 let u := SimplexCategory.const ⦋0⦌ ⦋n⦌ P.vertexIndex
 let v := SimplexCategory.const ⦋0⦌ ⦋n⦌ Q.vertexIndex
 have E : u ≫ SimplexCategory.δ P.face = v ≫ SimplexCategory.δ Q.face := by
   ext a : 3
   apply P.vertex_eq.trans Q.vertex_eq.symm
 exact faceSimplex_obj_eq f P.face Q.face P.face_ne Q.face_ne u v
   (faceSimplex_eq f e P.face Q.face P.face_ne Q.face_ne u v E) 0

private lemma edge_heq {a b c d} {j k} (hj : j ≠ i) (hk : k ≠ i)
    (hx : j.succAbove a = k.succAbove b)
    (e' : j.succAbove c = k.succAbove d)
    (w : a ≤ c) (p : b ≤ d) :
    walk (faceSimplex f j hj) a c ≍ walk (faceSimplex f k hk) b d := by
 let θ := SimplexCategory.mkOfLe a c w
 let φ := SimplexCategory.mkOfLe b d p
 have E : θ ≫ SimplexCategory.δ j = φ ≫ SimplexCategory.δ k := by
   apply SimplexCategory.Hom.ext_one_left <;> first | exact hx | exact e'
 have L := faceSimplex_eq f e j k hj hk θ φ E
 have hL (X Y : ComposableArrows C 1) (h : X = Y) : walk X 0 1 ≍ walk Y 0 1 := by rw [h]
 have z := hL _ _ L
 erw [walk_restrict θ _ 0 1, walk_restrict φ _ 0 1] at z
 exact z
omit e
private lemma eq_of_heq {A B A' B' : C} (x : A ⟶ B) (y : A' ⟶ B')
    (a : A = A') (b : B = B') (z : x ≍ y) :
    x = eqToHom a ≫ y ≫ eqToHom b.symm := by
 subst A'
 subst B'
 simp [_root_.eq_of_heq z]

private def centerFace {t} (P : CommonFace i t) : CommonFace i i := {P with vertexIndex := P.centerIndex, vertex_eq := P.center_eq}

private lemma inv_heq {A B A' B' : C} (x : A ⟶ B) (y : A' ⟶ B') (a : A = A') (b : B = B')
    (h : x ≍ y) :
    inv x ≍ inv y := by
 subst A' B'
 subst_eqs
 rfl

private lemma succAbove_le_iff (j : Fin (n+2)) {a b} : j.succAbove a ≤ j.succAbove b ↔ a ≤ b :=
  (Fin.strictMono_succAbove j).le_iff_le
include e
private lemma walk_heq {t} (P Q : CommonFace i t) :
    walk (faceSimplex f P.face P.face_ne) P.centerIndex P.vertexIndex ≍ walk
      (faceSimplex f Q.face Q.face_ne) Q.centerIndex Q.vertexIndex := by
 rcases le_total i t with w|w
 · refine edge_heq f e P.face_ne Q.face_ne (P.center_eq.trans Q.center_eq.symm)
     (P.vertex_eq.trans Q.vertex_eq.symm) ?_ ?_
   · exact (succAbove_le_iff _).mp (by rwa [P.vertex_eq, P.center_eq])
   exact (succAbove_le_iff _).mp (by rwa [Q.vertex_eq, Q.center_eq])
 rw [walk_sym, walk_sym (faceSimplex f Q.face _)]
 exact inv_heq _ _ (vertex_eq f e P Q) (vertex_eq f e (centerFace P) (centerFace Q))
   (edge_heq f e P.face_ne Q.face_ne (P.vertex_eq.trans Q.vertex_eq.symm)
     (P.center_eq.trans Q.center_eq.symm) ((succAbove_le_iff _).mp
       (by rwa [P.vertex_eq, P.center_eq])) ((succAbove_le_iff _).mp
       (by rwa [Q.vertex_eq, Q.center_eq])))
omit e
variable (k : n+2 ≥ 3)

private def chosenFace (t : Fin (n+2)) : CommonFace i t :=
  Classical.choice (CommonFace.nonempty k _)

private def obj (t : Fin (n+2)) : C :=
  (faceSimplex f (chosenFace (i := i) k t).face (chosenFace (i := i) k t).face_ne).obj
    (chosenFace (i := i) k t).vertexIndex

include e
private lemma obj_eq {t} (P : CommonFace i t) :
    obj f k t = (faceSimplex f P.face P.face_ne).obj P.vertexIndex :=
  vertex_eq f e (chosenFace k _) P

private def faceArrow {t} (P : CommonFace i t) : obj f k i ⟶ obj f k t :=
 eqToHom (obj_eq f e k (centerFace P)) ≫ walk (faceSimplex f P.face P.face_ne) P.centerIndex
   P.vertexIndex ≫ eqToHom (obj_eq f e k P).symm

set_option backward.isDefEq.respectTransparency false in
private lemma faceArrow_eq {t} (P Q : CommonFace i t) : faceArrow f e k P = faceArrow f e k Q := by
 unfold faceArrow
 rw [eq_of_heq _ _ (vertex_eq f e (centerFace P) (centerFace Q)) (vertex_eq f e P Q)
     (walk_heq f e P Q)]
 simp

private abbrev arrow (t : Fin (n+2)) := faceArrow f e k (chosenFace k t)

private def filler : ComposableArrows C (n+1) where
 obj := obj f k
 map {j t} _ := inv (arrow f e k j) ≫ arrow f e k t

private def centerPreimage (j) (h : j ≠ i) : Fin (n+1) :=
  Classical.choose (Fin.exists_succAbove_eq h.symm)

private def faceAt (j : Fin (n+2)) (h : j ≠ i) (s : Fin (n+1)) : CommonFace i (j.succAbove s) :=
 { face := j, face_ne := h, vertexIndex := s, centerIndex := centerPreimage j h, center_eq := Classical.choose_spec (Fin.exists_succAbove_eq h.symm), vertex_eq := rfl }

set_option backward.isDefEq.respectTransparency false in
private lemma filler_face (j : Fin (n+2)) (h : j ≠ i) :
    (nerve C).map (SimplexCategory.δ j).op (filler f e k) = faceSimplex f j h := by
 refine ComposableArrows.ext (F := ((toCat.map (SimplexCategory.δ j)).toFunctor ⋙ filler f e k))
   (fun z => obj_eq f e k (faceAt j h z)) ?_
 intro z hz
 change z < n at hz
 let s : Fin (n+1) := ⟨z, by omega⟩
 let r : Fin (n+1) := ⟨z+1, by omega⟩
 change inv (faceArrow f e k (chosenFace k (j.succAbove s))) ≫ faceArrow f e k
   (chosenFace k (j.succAbove r)) =
   eqToHom _ ≫ (faceSimplex f j h).map _ ≫ eqToHom _
 rw [faceArrow_eq f e k (chosenFace k _) (faceAt j h s), faceArrow_eq f e k (chosenFace k _)
     (faceAt j h r)]
 let F := faceSimplex f j h
 let v := (faceAt j h s).centerIndex
 have kbar := walk_comp F s v r
 change inv (eqToHom _ ≫ walk F v s ≫ eqToHom _) ≫ (eqToHom _ ≫ walk F v r ≫ eqToHom _) = _
 have invn : inv (walk F v s) = walk F s v := (walk_sym F s v).symm
 rw [IsIso.inv_comp, IsIso.inv_comp, invn]
 simp only [Category.assoc, eqToHom_trans_assoc, inv_eqToHom]
 change eqToHom _ ≫ walk F s v ≫ 𝟙 _ ≫ walk F v r ≫ eqToHom _ = _
 rw [Category.id_comp]
 rw [←Category.assoc (walk _ _ _), kbar, walk_le F (show s ≤ r by simp [s, r])]

private theorem fill_higher_horn (k : 3 ≤ n+2) : ∃ φ : Δ[n+1] ⟶ nerve C,
    ∀ (j : Fin (n+2)) (h : j ≠ i), stdSimplex.δ j ≫ φ = f j h := by
 refine ⟨(SSet.yonedaEquiv (X := nerve C) (n:=⦋n+1⦌)).symm (filler f e k),
     fun j h => SSet.yonedaEquiv.injective ?_⟩
 erw [← SSet.yonedaEquiv_naturality (SimplexCategory.δ j), Equiv.apply_symm_apply]; exact filler_face f e ..

end

private theorem fill_one_horn (i : Fin 2) (f : ∀ (j : Fin 2), j ≠ i → (Δ[0] ⟶ nerve C)) :
    ∃ φ : Δ[1] ⟶ nerve C, ∀ j h, stdSimplex.δ j ≫ φ = f j h := by
 let j := i.rev
 have hj : j ≠ i := by exact (show ∀ i : Fin 2, i.rev ≠ i from by decide) i
 let σ := stdSimplex.{max u v}.σ (0 : Fin 1)
 refine ⟨σ ≫ f j hj, fun r h => ?_⟩
 obtain rfl : r = j := (show ∀ i j k : Fin 2, j ≠ i → k ≠ i → k = j from by decide) _ _ _ hj h
 erw [← Category.assoc]; erw [show stdSimplex.δ j ≫ σ = 𝟙 Δ[0] from SSet.stdSimplex.ext₀]; simp

theorem kanComplex_nerve (C : Type u) [Groupoid.{v} C] : KanComplex (nerve C) := by
 apply KanComplex.iff.mpr
 intro n i f e
 cases n with
 | zero => exact fill_one_horn i f
 | succ n => exact fill_higher_horn f e (by omega)

end GroupoidNerve

end

end OAI.AlgebraicTopology.SimplicialSet.Lifting

namespace OAI.AlgebraicTopology.SimplicialSet.GroupoidCompletion

open _root_.CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite Limits HomotopicalAlgebra
noncomputable section
universe u

open Lifting SimplexCategory SSet.modelCategoryQuillen MorphismProperty SimplicialSet
open scoped Simplicial
variable {C D : Type u} [SmallCategory C] [SmallCategory D] {G H : Type u}
  [Groupoid.{u} G] [Groupoid.{u} H]

private abbrev IntervalCategory := ULift.{u} (Fin 2)

private def nerveCylinderMap : nerve (C × IntervalCategory) ⟶ nerve C ⊗ (Δ[1] : SSet.{u}) :=
 CartesianMonoidalCategory.lift (nerveMap (CategoryTheory.Prod.fst C IntervalCategory))
   (nerveMap (CategoryTheory.Prod.snd C IntervalCategory) ≫ (stdSimplex.isoNerve 1).inv)

private def zeroInclusion : C ⥤ (C×IntervalCategory) :=
  (𝟭 C).prod' ((Functor.const C).obj (ULift.up (0 : Fin 2)))

private def oneInclusion : C ⥤ (C×IntervalCategory) :=
  (𝟭 C).prod' ((Functor.const C).obj (ULift.up (1 : Fin 2)))

@[reassoc] private theorem nerveCylinderMap_zero :
    (nerveMap (zeroInclusion (C := C)) ≫ nerveCylinderMap = ι₀) := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.ext_apply; intro x
  apply Prod.ext rfl

  apply stdSimplex.objEquiv.injective
  ext k
  rfl

@[reassoc] private theorem nerveCylinderMap_one :
    (nerveMap (oneInclusion (C := C)) ≫ nerveCylinderMap = ι₁) := by
  apply NatTrans.ext; funext m; apply ConcreteCategory.ext_apply; intro x
  apply Prod.ext rfl
  apply stdSimplex.objEquiv.injective
  ext k
  rfl

private def endpointTransformation : zeroInclusion (C := C) ⟶ oneInclusion where
 app x := show (x, (_ : IntervalCategory))⟶(x, (_ : IntervalCategory)) from (𝟙 x, homOfLE (show (ULift.up (0 : Fin 2) : IntervalCategory.{u}) ≤ ULift.up 1 from by decide))
 naturality x y f := by
   apply CategoryTheory.Prod.hom_ext
   · exact (Category.comp_id f).trans (Category.id_comp f).symm
   · exact Subsingleton.elim ..

private def ofNerve (f : nerve C ⟶ nerve G) : C ⥤ G :=
  (nerveFunctor.preimage (X := Cat.of C) (Y := Cat.of G) f).toFunctor

@[simp] private lemma nerveMap_ofNerve (f : nerve C ⟶ nerve G) : nerveMap (ofNerve f) = f :=
 nerveFunctor.map_preimage (X := Cat.of C) (Y := Cat.of G) f

private lemma nerveMap_injective {F K : C ⥤ G} (e : nerveMap F = nerveMap K) : F = K :=
 congrArg (fun x : (Cat.of C⟶ Cat.of G) => x.toFunctor) (nerveFunctor.map_injective e)

private theorem iso_of_homotopy {F K : C ⥤ G} (h : SSet.Homotopy (nerveMap F) (nerveMap K)) :
    Nonempty (F ≅ K) := by
 let q := ofNerve (nerveCylinderMap ≫ h.h)
 have b : zeroInclusion ⋙ q = F := by apply nerveMap_injective; change nerveMap zeroInclusion ≫ nerveMap q = _; dsimp only [q]; rw [nerveMap_ofNerve, nerveCylinderMap_zero_assoc,h.h₀]
 have t : oneInclusion ⋙ q = K := by apply nerveMap_injective; change nerveMap oneInclusion ≫ nerveMap q = _; dsimp only [q]; rw [nerveMap_ofNerve,nerveCylinderMap_one_assoc,h.h₁]
 have : IsIso (Functor.whiskerRight endpointTransformation q) := NatIso.isIso_of_isIso_app _
 have i : (zeroInclusion ⋙ q) ≅ (oneInclusion ⋙ q) :=
   asIso (Functor.whiskerRight endpointTransformation q)
 exact ⟨eqToIso b.symm ≪≫ i ≪≫ eqToIso t⟩

private theorem iso_of_sameClass {a b : nerve C ⟶ nerve G} (h : SameClass a b) :
    Nonempty (ofNerve a ≅ ofNerve b) := by
 have k := _root_.Quot.eqvGen_exact h; clear h
 induction k with
 | rel f g k =>
   obtain ⟨h⟩ := k
   exact iso_of_homotopy (by rw [nerveMap_ofNerve, nerveMap_ofNerve]; exact h)
 | refl => exact ⟨Iso.refl _⟩
 | symm _ _ _ ih => rcases ih with ⟨u⟩; exact ⟨u.symm⟩
 | trans _ _ _ _ _ i j => rcases i with ⟨u⟩; rcases j with ⟨v⟩; exact ⟨u ≪≫ v⟩

lemma sameClass_iff_iso {F K : C ⥤ G} : SameClass (nerveMap F) (nerveMap K) ↔ Nonempty (F≅K) := by
 refine ⟨fun h => ?_, fun ⟨i⟩ => Quot.sound ⟨nerveHomotopy i.hom⟩⟩
 simpa only [nerveMap_injective (nerveMap_ofNerve (nerveMap F)), nerveMap_injective
     (nerveMap_ofNerve (nerveMap K))] using iso_of_sameClass h

open FreeGroupoid

private abbrev completionMap (C : Type u) [SmallCategory C] := nerveMap (FreeGroupoid.of C)

open Function

private lemma bijective_precompose_completion :
    Bijective (precompose (completionMap C) (Z := nerve G)) := by
 constructor
 · intro a b
   induction a using Quot.inductionOn with
   | _ a => induction b using Quot.inductionOn with
            | _ b =>
              rw [← nerveMap_ofNerve a, ← nerveMap_ofNerve b]; intro h
              apply sameClass_iff_iso.mpr
              exact Nonempty.map (liftNatIso _ _)
                ((sameClass_iff_iso (F := FreeGroupoid.of C ⋙ ofNerve a)
                    (K := FreeGroupoid.of C ⋙ ofNerve b)).mp h)
 intro a
 induction a using Quot.inductionOn with
 | _ a =>
   refine ⟨Quot.mk _ (nerveMap (FreeGroupoid.lift (ofNerve a))), congrArg (Quot.mk _) ?_⟩
   change nerveMap (_root_.CategoryTheory.FreeGroupoid.of C ⋙ FreeGroupoid.lift (ofNerve a)) = a
   rw [lift_spec, nerveMap_ofNerve]

private theorem bijective_precompose_lift {F : C⥤G} (h : KanTest.IsWeakEquiv (nerveMap F))
    (V : Type u) [Groupoid.{u} V] :
  Bijective (precompose (Z := nerve V) (nerveMap (FreeGroupoid.lift F))) := by
 have e :
     (precompose (Z := nerve V) (completionMap C)) ∘ (precompose (nerveMap (FreeGroupoid.lift F))) =
       precompose (nerveMap F) :=
   funext fun x => by
   rw [Function.comp_apply, precompose_comp];change precompose (Z := nerve V) (nerveMap (FreeGroupoid.of C ⋙ FreeGroupoid.lift F)) x = _
   rw [lift_spec]
 have r := h _ (GroupoidNerve.kanComplex_nerve V)
 rw [←e] at r
 have q : Bijective (precompose (Z := nerve V) (completionMap C)) := bijective_precompose_completion
 exact ⟨Injective.of_comp r.1, fun y => by obtain ⟨x, k⟩ := r.2 (precompose (completionMap C) y); exact ⟨x, q.1 k⟩⟩

lemma isEquivalence_lift (F : C ⥤ G) (h : KanTest.IsWeakEquiv (nerveMap F)) :
    (FreeGroupoid.lift F).IsEquivalence := by
 let L := FreeGroupoid.lift F
 obtain ⟨g, p⟩ :=
   (bijective_precompose_lift h (FreeGroupoid C)).2 (Quot.mk _ (nerveMap (𝟭 (FreeGroupoid C))))
 induction g using Quot.inductionOn with
 | _ g =>
   let T := ofNerve g
   have a : SameClass (nerveMap L ≫ nerveMap T) (𝟙 _) := by
     rw [show nerveMap T = g from nerveMap_ofNerve g];exact p
   have b : SameClass (nerveMap T ≫ nerveMap L) (𝟙 _) := by
     apply (bijective_precompose_lift h G).1
     have q : SameClass ((nerveMap L ≫ nerveMap T) ≫ nerveMap L) ((𝟙 _) ≫ nerveMap L) :=
       congrArg (postcompose (nerveMap L)) a
     rw [Category.id_comp, Category.assoc] at q
     change SameClass (nerveMap L ≫ _) (nerveMap L ≫ 𝟙 _)
     rwa [Category.comp_id]
   obtain ⟨i⟩ := (sameClass_iff_iso (F := L ⋙ T) (K := 𝟭 _)).mp a
   obtain ⟨j⟩ := (sameClass_iff_iso (F := T ⋙ L) (K := 𝟭 _)).mp b
   exact (CategoryTheory.Equivalence.mk L T i.symm j).isEquivalence_functor

variable {J : Type u} [SmallCategory J]

def nerveCompletion (D : J⥤ Cat.{u, u}) := D ⋙ Grpd.free ⋙ Grpd.forgetToCat ⋙ nerveFunctor

instance (D : J⥤ Cat.{u, u}) (j) : KanComplex ((nerveCompletion D).obj j) :=
  GroupoidNerve.kanComplex_nerve _

end

end OAI.AlgebraicTopology.SimplicialSet.GroupoidCompletion
