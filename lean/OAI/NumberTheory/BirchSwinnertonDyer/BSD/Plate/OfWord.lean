module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic

/-!
# Words as singleton-diagram morphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' u u'

namespace BSD.Plate.Dia

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {X Y Z : C}

/-- Morphisms between singleton diagrams are words of morphisms. -/
@[instance_reducible]
def ofWord : Word (X ⟶ Y) ≃+ (of X ⟶ᵈ of Y) where
  toFun w := discreteHom
    (fun _ ↦ w.map (fun f ↦ ⟨(), f⟩))
    (fun _ ↦ .of_forall fun _ ↦ rfl)
  invFun f := (f.mat ()).map (fun g ↦ g.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma mat_ofWord (w : Word (X ⟶ Y)) :
    (ofWord w).mat = fun _ ↦ w.map (fun f ↦ ⟨(), f⟩) := rfl

lemma ofWord_symm (f : of X ⟶ᵈ of Y) :
    ofWord.symm f = (f.mat ()).map (fun g ↦ g.2) := rfl

@[simp] lemma ofWord_single (f : X ⟶ Y) : ofWord (.single f) = ofHom f := rfl

@[simp] lemma ofWord_symm_ofHom (f : X ⟶ Y) : ofWord.symm (ofHom f) = .single f := rfl

@[simp] lemma ofWord_symm_id (X : C) : ofWord.symm (of X).id = .single (𝟙 X) := rfl

lemma ofWord_post (w : Word (X ⟶ Y)) (v : Word (Y ⟶ Z)) :
    ofWord w ≫ᵈ ofWord v = ofWord (w.bind fun f ↦ v.map fun g ↦ f ≫ g) := rfl

lemma ofWord_post_ofHom (w : Word (X ⟶ Y)) (g : Y ⟶ Z) :
    ofWord w ≫ᵈ ofHom g = ofWord (w.map fun f ↦ f ≫ g) := rfl

lemma ofHom_post_ofWord (f : X ⟶ Y) (v : Word (Y ⟶ Z)) :
    ofHom f ≫ᵈ ofWord v = ofWord (v.map fun g ↦ f ≫ g) := rfl

lemma map_ofWord (w : Word (X ⟶ Y)) (F : C ⥤ C') :
    (ofWord w).map F = ofWord (w.map F.map) := rfl

/-! Additional sum lemmas. -/

namespace Hom

variable {D E K : Dia C} {k : ℤ} {ι : Type*}

lemma sum_post (s : Finset ι) (f : ι → D.Hom E k) (g : E ⟶ᵈ K) :
    (∑ i ∈ s, f i) ≫ᵈ g = ∑ i ∈ s, f i ≫ᵈ g :=
  map_sum (AddMonoidHom.mk' (· ≫ᵈ g) (fun x y ↦ add_post x y g)) f s

lemma post_sum (f : D.Hom E k) (s : Finset ι) (g : ι → (E ⟶ᵈ K)) :
    f ≫ᵈ (∑ i ∈ s, g i) = ∑ i ∈ s, f ≫ᵈ g i :=
  map_sum (AddMonoidHom.mk' (f ≫ᵈ ·) (post_add f)) g s

end Hom

end BSD.Plate.Dia

namespace BSD.Plate.Word

variable {A B ι : Type*}

lemma sum_map (s : Finset ι) (f : ι → Word A) (g : A → B) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  refine Word.ext fun _ _ _ ↦ ?_
  simp

lemma sum_bind (s : Finset ι) (f : ι → Word A) (g : A → Word B) :
    (∑ i ∈ s, f i).bind g = ∑ i ∈ s, (f i).bind g := by
  refine Word.ext fun _ _ _ ↦ ?_
  simp

end BSD.Plate.Word

end OAI.NumberTheory.BirchSwinnertonDyer
