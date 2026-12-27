module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Blocks

/-! # Echo coordinates and extracting blocks from the differential

`echo s i` and `πecho s i` are aliases for echo inclusion and projection at
degree `i+1`, without arithmetic casts on their source and target.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Paired

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]
  {I : Type*} [AddCommGroup I] [One I] {R S : I → C} (s : Sums R) (t : Sums S)

def echo (i : I) : R i ⟶ (s (i + 1)).pt :=
  eqToHom (by simp) ≫ (s _).inl

def πecho (i : I) : (s (i + 1)).pt ⟶ R i :=
  (s _).fst ≫ eqToHom (by simp)

@[reassoc (attr := simp)]
lemma echo_πecho (i : I) : echo s i ≫ πecho s i = 𝟙 _ := by simp [echo, πecho]

@[reassoc (attr := simp)]
lemma echo_snd (i : I) : echo s i ≫ (s (i + 1)).snd = 0 := by simp [echo]

@[reassoc (attr := simp)]
lemma inr_πecho (i : I) : (s (i + 1)).inr ≫ πecho s i = 0 := by simp [πecho]

@[reassoc]
lemma echo_total (i : I) :
    πecho s i ≫ echo s i + (s (i + 1)).snd ≫ (s (i + 1)).inr = 𝟙 _ := by simp [echo, πecho]

omit [Preadditive C] [AddCommGroup I] [One I] in
@[reassoc]
lemma shift_cast (f : ∀ i, R i ⟶ S i) {i j : I} (h : i = j) :
    eqToHom (congrArg R h) ≫ f j = f i ≫ eqToHom (congrArg S h) := by subst h; simp

@[reassoc]
lemma echo_map (f : ∀ i, R i ⟶ S i) (i : I) :
    echo s i ≫ (s _).map (t (i + 1)) (f _) (f _) = f i ≫ echo t i := by
  simp only [echo, Category.assoc, BinSum.inl_map]
  exact shift_cast_assoc f (by simp) _

@[reassoc]
lemma map_πecho (f : ∀ i, R i ⟶ S i) (i : I) :
    (s (i + 1)).map (t _) (f _) (f _) ≫ πecho t i = πecho s i ≫ f i := by
  simp only [πecho, Category.assoc, BinSum.map_fst_assoc]
  rw [shift_cast f (add_sub_cancel_right ..)]

variable (F : C ⥤ D) [F.Additive]

lemma image_echo (i : I) :
    F.map (echo s i) = echo (R := fun i ↦ F.obj (R i)) (fun j ↦ (s j).image F) i := by
  simp only [echo, F.map_comp, eqToHom_map]
  rfl

lemma image_πecho (i : I) :
    F.map (πecho s i) = πecho (R := fun i ↦ F.obj (R i)) (fun j ↦ (s j).image F) i := by
  simp only [πecho, F.map_comp, eqToHom_map]
  rfl

lemma echo_ext {i : I} {A : C} {f g : A ⟶ (s (i + 1)).pt}
    (h : f ≫ πecho s i = g ≫ πecho s i)
    (h' : f ≫ (s _).snd = g ≫ (s _).snd) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← echo_total s i]
  simp [← Category.assoc, h, h']

lemma echo_ext' {i : I} {A : C} {f g : (s (i + 1)).pt ⟶ A}
    (h : echo s i ≫ f = echo s i ≫ g)
    (h' : (s _).inr ≫ f = (s _).inr ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← echo_total s i]
  simp [h, h']

namespace Blocks

variable (dd : ∀ i, (s i).pt ⟶ (s (i + 1)).pt)

@[simps]
def ofD : Blocks R where
  a i := echo s i ≫ dd _ ≫ πecho s _
  b i := echo s i ≫ dd _ ≫ (s _).snd
  c i := (s i).inr ≫ dd i ≫ (s _).snd
  p i := (s i).inr ≫ dd i ≫ πecho s _

variable (x : Blocks R)

@[reassoc]
lemma echo_d_πecho (i : I) :
    echo s i ≫ x.d s _ ≫ πecho s (i + 1) = x.a i := by
  simp only [echo, d, block', πecho, Category.assoc, BinSum.mat_fst_assoc,
    BinSum.inl_desc_assoc]
  rw [shift_cast_assoc x.a (add_sub_cancel_right ..).symm]
  simp

@[reassoc]
lemma echo_d_snd (i : I) :
    echo s i ≫ x.d s _ ≫ (s (i + 1 + 1)).snd = x.b i := by
  simp only [echo, d, block', Category.assoc, BinSum.mat_snd, BinSum.inl_desc]
  rw [shift_cast_assoc x.b (add_sub_cancel_right ..).symm]
  simp

@[reassoc]
lemma inr_d_snd (i : I) :
    (s i).inr ≫ x.d s i ≫ (s _).snd = x.c i := by simp [d, block']

@[reassoc]
lemma inr_d_πecho (i : I) :
    (s i).inr ≫ x.d s i ≫ πecho s _ = x.p i := by simp [d, block', πecho]

@[simp]
lemma ofD_d : ofD s (x.d s) = x := by
  ext <;> simp [echo_d_πecho, echo_d_snd, inr_d_snd, inr_d_πecho]

@[simp]
lemma d_ofD (i : I) : (ofD s dd).d s i = dd i := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp⟩
  apply echo_ext s <;> apply echo_ext' s
  · exact echo_d_πecho ..
  · exact inr_d_πecho ..
  · exact echo_d_snd ..
  · exact inr_d_snd ..

lemma ext_d (y : Blocks R) (h : ∀ i, x.d s i = y.d s i) : x = y := by
  rw [← ofD_d s x, funext h, ofD_d]

lemma isDiff_ofD (h : ∀ i, dd i ≫ dd _ = 0) : IsDiff (ofD s dd) := by
  rw [isDiff_iff _ s]
  simpa

lemma map_ofD :
    (ofD s dd).map F = ofD (fun i ↦ (s i).image F) (fun i ↦ F.map (dd i)) := by
  apply ext_d (fun i ↦ (s i).image F)
  intro i
  rw [d_ofD]
  simpa only [d_ofD] using! (map_d F (ofD s dd) s i).symm

end Blocks

end BSD.P3.Paired

end OAI.NumberTheory.BirchSwinnertonDyer
