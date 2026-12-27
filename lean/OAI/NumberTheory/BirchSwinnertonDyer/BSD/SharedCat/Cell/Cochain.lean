module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cobound

/-!
# Cellular cochain complex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

variable {ι : Type w} [Preorder ι] (c : Cell ι)
  {C : Type u} [Category.{v} C]

/-- Required product shapes for cochain complex. -/
abbrev HasCochain (C : Type u) [Category.{v} C] :=
  ∀ n, HasLimitsOfShape (Discrete {i // c.deg i = n}) C

variable [Preadditive C] [c.HasCochain C] (X : ι ⥤ C)

def term (n : ℤ) : C := ∏ᶜ fun i : {i // c.deg i = n} => X.obj i

/-- Projection (zero in other degrees). -/
def proj (n : ℤ) (i : ι) : c.term X n ⟶ X.obj i :=
  if h : c.deg i = n then Pi.π (fun i : {i // c.deg i = n} => X.obj i) ⟨i,h⟩ else 0

def diff (n : ℤ) : c.term X n ⟶ c.term X (n+1) :=
  Pi.lift (f := fun i : {i // c.deg i = n+1} => X.obj i) (fun i => c.δ X (c.proj X n) i)

lemma proj_ext {A : C} {n} {f g : A ⟶ c.term X n}
    (h : ∀ i, c.deg i = n → f ≫ c.proj X n i = g ≫ c.proj X n i) : f = g := by
  apply Pi.hom_ext
  rintro ⟨i,hi⟩
  simpa only [proj, _root_.dite_eq_left hi] using! h i hi

lemma diff_proj (n j) : c.diff X n ≫ c.proj X (n+1) j = c.δ X (c.proj X n) j := by
  unfold proj at *
  split
  · exact Pi.lift_comp_π ..
  next h =>
    rw [comp_zero]
    symm
    apply δ_zero
    intro i hi
    rw [_root_.dite_eq_right]
    intro he
    exact h ((c.step hi).symm.trans (congrArg (· + 1) he))

lemma diff_sq (n) : c.diff X n ≫ c.diff X (n+1) = 0 := by
  apply proj_ext
  intro i hi
  rw [zero_comp, Category.assoc, diff_proj, comp_δ]
  simp [diff_proj]

/-- Cellular cochain complex with coefficients in X. -/
def cochain : CochainComplex C ℤ :=
  CochainComplex.of (c.term X) (c.diff X) (c.diff_sq X)

/-- Projection from cell cochains (zero in other degrees). -/
def π (n : ℤ) (i : ι) : (c.cochain X).X n ⟶ X.obj i := c.proj X n i


lemma π_zero {n i} (h : c.deg i ≠ n) : c.π X n i = 0 := _root_.dite_eq_right h

lemma π_ext {A : C} {n} {f g : A ⟶ (c.cochain X).X n}
    (h : ∀ i, c.deg i = n → f ≫ c.π X n i = g ≫ c.π X n i) : f = g :=
  c.proj_ext X h

lemma d_π (n j) :
    (c.cochain X).d n (n+1) ≫ c.π X (n+1) j = c.δ X (c.π X n) j := by
  change CochainComplex.of.d (c.term X) (c.diff X) n (n+1) ≫ c.proj X (n+1) j =
    c.δ X (c.proj X n) j
  rw [CochainComplex.of_d, diff_proj]

/-- Lift into cochain terms. -/
def lift {A : C} (n : ℤ) (g : ∀ i, c.deg i = n → (A ⟶ X.obj i)) :
    A ⟶ (c.cochain X).X n :=
  Pi.lift (f := fun i : {i // c.deg i = n} => X.obj i) (fun i => g i i.2)

@[reassoc]
lemma lift_π {A : C} {n} (g : ∀ i, c.deg i = n → (A ⟶ X.obj i)) (i) (hi : c.deg i = n) :
    c.lift X n g ≫ c.π X n i = g i hi := by
  unfold π proj
  rw [_root_.dite_eq_left hi]
  exact Pi.lift_comp_π ..

variable {X} {Y : ι ⥤ C} (f : X ⟶ Y)

def mapTerm (n) : (c.cochain X).X n ⟶ (c.cochain Y).X n :=
  c.lift Y n (fun i _ => c.π X n i ≫ f.app i)

lemma mapTerm_π (n i) : c.mapTerm f n ≫ c.π Y n i = c.π X n i ≫ f.app i := by
  by_cases h : c.deg i = n
  · unfold mapTerm; exact lift_π _ _ _ _ h
  rw [π_zero _ Y h, π_zero _ X h, comp_zero, zero_comp]

/-- Map of cellular cochain complexes. -/
def cochainMap : c.cochain X ⟶ c.cochain Y where
  f := c.mapTerm f
  comm' := by
    rintro n _ rfl
    apply π_ext
    intro j hj
    rw [Category.assoc, d_π, comp_δ, Category.assoc, mapTerm_π, ← Category.assoc, d_π, δ_naturality]
    simp [mapTerm_π]

@[reassoc]
lemma cochainMap_π (n i) : (c.cochainMap f).f n ≫ c.π Y n i = c.π X n i ≫ f.app i :=
  c.mapTerm_π f n i

/-- Cellular cochain functor. -/
def cochainFunctor : (ι ⥤ C) ⥤ CochainComplex C ℤ where
  obj := c.cochain
  map := c.cochainMap
  map_id X := by
    ext n
    apply π_ext
    intros
    simp [cochainMap_π]
  map_comp _ _ := by
    ext n
    apply π_ext
    intros
    simp [cochainMap_π, cochainMap_π_assoc]

end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
