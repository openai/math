module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Basic

/-! # Degree-zero changes of source and target -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
open CategoryTheory CategoryTheory.Limits

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G H K : T ⥤ C} {d e : T}

lemma prepend_append (f : Sat F G d) (a : H ⟶ F) (b : G ⟶ K) :
    (f.prepend a).append b = (f.append b).prepend a := by ext; simp

lemma prepend_prepend (f : Sat F G d) (a : H ⟶ F) (b : K ⟶ H) :
    (f.prepend a).prepend b = f.prepend (b ≫ a) := by ext; simp

lemma append_append (f : Sat F G d) (a : G ⟶ H) (b : H ⟶ K) :
    (f.append a).append b = f.append (a ≫ b) := by ext; simp

lemma prepend_id (f : Sat F G d) :
    f.prepend (𝟙 F) = f := by ext; simp

lemma append_id (f : Sat F G d) :
    f.append (𝟙 G) = f := by ext; simp

lemma prepend_comp (f : Sat F G d) (g : Sat G H e) (a : K ⟶ F) :
    (f.prepend a).comp g = (f.comp g).prepend a := by ext; simp

lemma comp_append (f : Sat F G d) (g : Sat G H e) (a : H ⟶ K) :
    f.comp (g.append a) = (f.comp g).append a := by ext; simp

lemma append_comp (f : Sat F G d) (a : G ⟶ H) (g : Sat H K e) :
    (f.append a).comp g = f.comp (g.prepend a) := by ext; simp

lemma ofNat_comp_left (a : H ⟶ F) (f : Sat F G d) :
    (ofNat a).comp f = (f.prepend a).relax (zero_add d).ge := by ext; simp

lemma comp_ofNat_right (f : Sat F G d) (a : G ⟶ H) :
    f.comp (ofNat a) = (f.append a).relax (add_zero d).ge := by
  ext x y h
  rw [comp_app _ _ (y:=y) (by simpa using h) (by simp)]
  simp

lemma ofNat_append (a : H ⟶ F) (b : F ⟶ G) :
    (ofNat a).append b = ofNat (a ≫ b) := by ext; simp

lemma ofNat_prepend (a : F ⟶ G) (b : H ⟶ F) :
    (ofNat a).prepend b = ofNat (b ≫ a) := by ext; simp

section
variable [HasZeroMorphisms C]

lemma zero_append (a : G ⟶ H) :
    (0 : Sat F G d).append a = 0 := by ext; simp

lemma append_zero (f : Sat F G d) :
    f.append (0 : G ⟶ H) = 0 := by ext; simp

lemma zero_prepend (a : H ⟶ F) :
    (0 : Sat F G d).prepend a = 0 := by ext; simp

lemma prepend_zero (f : Sat F G d) :
    f.prepend (0 : H ⟶ F) = 0 := by ext; simp

end

variable {α : Type*} (t : Finset α)

lemma relax_append (f : Sat F G d) (h : d ≤ e) (a : G ⟶ H) :
    (f.relax h).append a = (f.append a).relax h := rfl

section
variable [Preadditive C]

lemma add_append (f g : Sat F G d) (a : G ⟶ H) :
    (f + g).append a = f.append a + g.append a := by ext; simp

lemma append_add (f : Sat F G d) (a b : G ⟶ H) :
    f.append (a + b) = f.append a + f.append b := by ext; simp

lemma sub_append (f g : Sat F G d) (a : G ⟶ H) :
    (f - g).append a = f.append a - g.append a := by ext; simp

lemma append_sub (f : Sat F G d) (a b : G ⟶ H) :
    f.append (a - b) = f.append a - f.append b := by ext; simp

lemma neg_append (f : Sat F G d) (a : G ⟶ H) :
    (-f).append a = -f.append a := by ext; simp

lemma append_neg (f : Sat F G d) (a : G ⟶ H) :
    f.append (-a) = -f.append a := by ext; simp

lemma sum_append (f : α → Sat F G d) (a : G ⟶ H) :
    (∑ i ∈ t, f i).append a = ∑ i ∈ t, (f i).append a := by
  ext; simp [Preadditive.sum_comp]

lemma append_sum (f : Sat F G d) (a : α → (G ⟶ H)) :
    f.append (∑ i ∈ t, a i) = ∑ i ∈ t, f.append (a i) := by
  ext; simp [Preadditive.comp_sum]

end

lemma relax_prepend (f : Sat F G d) (h : d ≤ e) (a : H ⟶ F) :
    (f.relax h).prepend a = (f.prepend a).relax h := rfl

section
variable [Preadditive C]

lemma add_prepend (f g : Sat F G d) (a : H ⟶ F) :
    (f + g).prepend a = f.prepend a + g.prepend a := by ext; simp

lemma prepend_add (f : Sat F G d) (a b : H ⟶ F) :
    f.prepend (a + b) = f.prepend a + f.prepend b := by ext; simp

lemma sub_prepend (f g : Sat F G d) (a : H ⟶ F) :
    (f - g).prepend a = f.prepend a - g.prepend a := by ext; simp

lemma prepend_sub (f : Sat F G d) (a b : H ⟶ F) :
    f.prepend (a - b) = f.prepend a - f.prepend b := by ext; simp

lemma neg_prepend (f : Sat F G d) (a : H ⟶ F) :
    (-f).prepend a = -f.prepend a := by ext; simp

lemma prepend_neg (f : Sat F G d) (a : H ⟶ F) :
    f.prepend (-a) = -f.prepend a := by ext; simp

lemma sum_prepend (f : α → Sat F G d) (a : H ⟶ F) :
    (∑ i ∈ t, f i).prepend a = ∑ i ∈ t, (f i).prepend a := by
  ext; simp [Preadditive.comp_sum]

lemma prepend_sum (f : Sat F G d) (a : α → (H ⟶ F)) :
    f.prepend (∑ i ∈ t, a i) = ∑ i ∈ t, f.prepend (a i) := by
  ext; simp [Preadditive.sum_comp]

end
lemma relax_sum [Preadditive C] (f : α → Sat F G d) (h : d ≤ e) :
    (∑ i ∈ t, f i).relax h = ∑ i ∈ t, (f i).relax h :=
  map_sum (relaxHom h) f t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat
