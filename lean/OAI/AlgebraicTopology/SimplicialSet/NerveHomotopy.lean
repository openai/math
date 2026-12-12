import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
A natural transformation induces a simplicial homotopy between the maps of nerves.
-/

namespace OAI.AlgebraicTopology.SimplicialSet

open _root_.CategoryTheory Simplicial SSet MonoidalCategory SimplicialObject Opposite
open scoped Simplicial
noncomputable section
universe u v

variable {A B : Type u}[Category.{v} A] [Category.{v} B] {F G : A ⥤ B} (τ : F ⟶ G)

abbrev natTransFunctor : Fin 2 × A ⥤ B := Functor.uncurry.obj (ComposableArrows.mk₁ τ)

variable (m : SimplexCategory)

abbrev intervalFunctor (x : (Δ[1] : SSet.{u}).obj (op m)) : Fin (m.len+1) ⥤ Fin 2 :=
  (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x)).toFunctor

include τ in
private def nerveCylinderApp (m : SimplexCategoryᵒᵖ) :
    (((nerve A) ⊗ (Δ[1] : SSet.{max u v})).obj m) → ((nerve B).obj m) :=
  fun ⟨x, y⟩ =>
 ((intervalFunctor.{max u v} m.unop y).prod' x) ⋙ natTransFunctor τ

include τ in
private def nerveCylinder : (nerve A ⊗ Δ[1]) ⟶ nerve B where
 app m := ↾(nerveCylinderApp τ m)
 naturality := by
  intro m n i
  apply ConcreteCategory.ext_apply; rintro ⟨x, y⟩; rfl

private lemma intervalFunctor_zero (m : SimplexCategory) (x : (nerve A).obj (op m)) :
 intervalFunctor.{max u v} m ((ι₀.app (op m) x : (nerve A ⊗ Δ[1]).obj (op m)).2) =
   (Functor.const _).obj (0 : Fin 2) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

private lemma natTransFunctor_zero {n : ℕ} (j : ComposableArrows A n) :
    (((Functor.const _).obj (0 : Fin 2)).prod' j) ⋙ natTransFunctor τ = j ⋙ F := by
 refine CategoryTheory.Functor.ext (fun x => rfl) (fun X Y f => ?_)
 change (𝟙 _) ≫ _ = eqToHom _ ≫ _ ≫ eqToHom _
 simp

private lemma nerveCylinder_zero : ι₀ ≫ nerveCylinder τ = nerveMap F := by
 ext1 m
 apply ConcreteCategory.ext_apply; intro x
 change (((intervalFunctor.{max u v} m.unop ((ι₀.app m x : (nerve A ⊗ Δ[1]).obj m).2)).prod' x) ⋙
     natTransFunctor τ) = _
 rw [intervalFunctor_zero]
 exact natTransFunctor_zero τ _

private lemma intervalFunctor_one (m : SimplexCategory) (x : (nerve A).obj (op m)) :
 intervalFunctor.{max u v} m ((ι₁.app (op m) x : (nerve A ⊗ Δ[1]).obj (op m)).2) =
   (Functor.const _).obj (1 : Fin 2) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

private lemma natTransFunctor_one {n : ℕ} (j : ComposableArrows A n) :
    (((Functor.const _).obj (1 : Fin 2)).prod' j) ⋙ natTransFunctor τ = j ⋙ G := by
 refine CategoryTheory.Functor.ext (fun x => rfl) (fun X Y f => ?_)
 change (𝟙 _) ≫ _ = eqToHom _ ≫ _ ≫ eqToHom _
 simp

private lemma nerveCylinder_one : ι₁ ≫ nerveCylinder τ = nerveMap G := by
 ext1 m
 apply ConcreteCategory.ext_apply; intro x
 change (((intervalFunctor.{max u v} m.unop ((ι₁.app m x : (nerve A ⊗ Δ[1]).obj m).2)).prod' x) ⋙
     natTransFunctor τ) = _
 rw [intervalFunctor_one]
 exact natTransFunctor_one τ _

private lemma emptyCylinder_ext {X : SSet} {Y} {f g : ((⊥ : X.Subcomplex) : SSet) ⊗ (Δ[1]) ⟶ Y} :
    f = g := by
 ext1 i
 apply ConcreteCategory.ext_apply
 rintro ⟨x, y⟩
 have v : x.val ∈ (∅: Set _) := x.prop
 exact False.elim v

def nerveHomotopy : SSet.Homotopy (nerveMap F) (nerveMap G) :=
  ⟨nerveCylinder τ, nerveCylinder_zero τ, nerveCylinder_one τ, emptyCylinder_ext⟩

open Function

open Classical in

abbrev HomotopyClasses (X Y : SSet.{u}) := Quot (fun f g : X ⟶ Y => Nonempty (SSet.Homotopy f g))

variable {X Y Z W : SSet.{u}}

def whiskerHomotopyLeft {f g : Y ⟶ Z} (H : SSet.Homotopy f g) (p : X⟶Y) :
    SSet.Homotopy (p ≫ f) (p≫ g) := by
 refine ⟨p ▷ (Δ[1]) ≫ H.h, ?_, ?_, emptyCylinder_ext⟩
 · rw [← Category.assoc, ι₀_comp]
   erw [Category.assoc, H.h₀]; rfl
 · rw [← Category.assoc, ι₁_comp]; erw [Category.assoc, H.h₁]; rfl

def whiskerHomotopyRight {f g : X⟶Y} (H : SSet.Homotopy f g) (p : Y⟶Z) :
    SSet.Homotopy (f ≫ p) (g ≫ p) :=
 ⟨H.h ≫ p, by erw [← Category.assoc, SSet.Homotopy.h₀]; rfl, by erw [← Category.assoc, SSet.Homotopy.h₁]; rfl, emptyCylinder_ext⟩

def precompose (f : X⟶Y) : HomotopyClasses Y Z → HomotopyClasses X Z :=
  Quot.map (f ≫ ·) (fun _ _ ⟨H⟩ => ⟨whiskerHomotopyLeft H f⟩)

def postcompose (f : Y⟶Z) : HomotopyClasses X Y → HomotopyClasses X Z :=
  Quot.map (·≫ f) (fun _ _ ⟨H⟩ => ⟨whiskerHomotopyRight H f⟩)

lemma precompose_comp (f:X⟶Y) (g:Y⟶Z) (a: HomotopyClasses Z W) : precompose f (precompose g a)=precompose (f≫g) a:= by induction a using Quot.inductionOn with | _ a => exact congrArg (Quot.mk _) (Category.assoc _ _ _).symm

lemma postcompose_comp (f:X⟶Y) (g:Y⟶Z) (a: HomotopyClasses W X) : postcompose g (postcompose f a)=postcompose (f≫g) a:= by induction a using Quot.inductionOn with | _ a=> exact congrArg (Quot.mk _) (Category.assoc _ _ _)

end

end OAI.AlgebraicTopology.SimplicialSet

namespace OAI.AlgebraicTopology.SimplicialSet

open _root_.CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed SimplicialObject Opposite
  Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
universe u

variable {A B X Y : SSet.{u}}

abbrev vertexZero : (Δ[1] : SSet.{u}).Subcomplex := horn _ 0

abbrev vertexZeroInclusion := vertexZero.{u}.ι

open CartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
lemma whisker_vertexZero (B : SSet.{u}) :
    B ◁ vertexZeroInclusion.{u} = fst B (vertexZero : SSet) ≫ ι₀ := by
 apply NatTrans.ext
 funext i
 apply ConcreteCategory.ext_apply; rintro ⟨b, t⟩; apply Prod.ext
 · rfl
 obtain ⟨n⟩ := i; obtain ⟨n⟩ := n; change t.val = (ι₀.app _ b |>.2)
 apply DFunLike.ext'; funext j
 obtain ⟨v, p, w⟩ := (mem_horn_iff_notMem_range t.val _).mp t.prop
 change t.val j = 0

 fin_cases v
 contradiction
 apply Classical.byContradiction; intro e; exact w ⟨j, (show ∀ a : Fin 2, a ≠ 0→a = 1 by decide) (t.val j) e⟩

end

end OAI.AlgebraicTopology.SimplicialSet
