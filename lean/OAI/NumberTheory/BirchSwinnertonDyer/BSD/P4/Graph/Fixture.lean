module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Fixing finite coordinates

Chosen coordinates on `Y`, identifying it as the direct sum of copies of
`X`. Useful for fixing a Lie basis through realizations.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Preadditive C]

@[ext]
structure Fixture (ι : Type) [Fintype ι] (X Y : C) where
  col : ι → (X ⟶ Y)
  row : ι → (Y ⟶ X)
  col_row_self : ∀ i, col i ≫ row i = 𝟙 _
  col_row_ne : ∀ {i j}, i ≠ j → col i ≫ row j = 0
  total : ∑ i, row i ≫ col i = 𝟙 _

variable {ι : Type} [Fintype ι] {X Y X' Y' : C}

namespace Fixture

attribute [reassoc (attr := simp)] col_row_self
attribute [reassoc] col_row_ne
attribute [simp] total

variable (u : Fixture ι X Y)

@[reassoc]
lemma col_row [DecidableEq ι] (i j) : u.col i ≫ u.row j = if i = j then 𝟙 _ else 0 := by
  split
  · subst j; exact u.col_row_self _
  · exact u.col_row_ne ‹_›

variable {D : Type*} [Category* D] [Preadditive D]

@[simps]
def image (F : C ⥤ D) [F.Additive] : Fixture ι (F.obj X) (F.obj Y) where
  col i := F.map (u.col i)
  row i := F.map (u.row i)
  col_row_self i := by rw [← F.map_comp, col_row_self, F.map_id]
  col_row_ne h := by rw [← F.map_comp, u.col_row_ne h, F.map_zero]
  total := by simp_rw [← F.map_comp]; rw [← F.map_sum, total, F.map_id]

@[simps]
def pre (e : X' ≅ X) : Fixture ι X' Y where
  col i := e.hom ≫ u.col i
  row i := u.row i ≫ e.inv
  col_row_self i := by simp
  col_row_ne h := by simp [u.col_row_ne_assoc h]
  total := by simp

@[simps]
def post (e : Y ≅ Y') : Fixture ι X Y' where
  col i := u.col i ≫ e.hom
  row i := e.inv ≫ u.row i
  col_row_self i := by simp
  col_row_ne h := by simp [u.col_row_ne h]
  total := by
    simp_rw [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp_rw [← Category.assoc _ _ e.hom]
    rw [← Preadditive.sum_comp, total, Category.id_comp, Iso.inv_hom_id]

include u in
lemma col_ext {f g : Y ⟶ Y'} (h : ∀ i, u.col i ≫ f = u.col i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← u.total]
  simp only [Preadditive.sum_comp, Category.assoc, h]

include u in
lemma row_ext {f g : Y' ⟶ Y} (h : ∀ i, f ≫ u.row i = g ≫ u.row i) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← u.total]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

lemma col_unique {u v : Fixture ι X Y} (h : ∀ i, u.col i = v.col i) : u = v := by
  classical
  refine Fixture.ext (funext h) ?_
  funext i
  exact u.col_ext (fun j => by rw [col_row, h, col_row])

lemma row_unique {u v : Fixture ι X Y} (h : ∀ i, u.row i = v.row i) : u = v := by
  classical
  refine Fixture.ext ?_ (funext h)
  funext i
  exact u.row_ext (fun j => by rw [col_row, h, col_row])

def desc (f : ι → (X ⟶ Y')) : Y ⟶ Y' := ∑ i, u.row i ≫ f i
def lift (f : ι → (Y' ⟶ X)) : Y' ⟶ Y := ∑ i, f i ≫ u.col i

@[reassoc (attr := simp)]
lemma col_desc (f : ι → (X ⟶ Y')) (i : ι) : u.col i ≫ u.desc f = f i := by
  rw [desc, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    rw [u.col_row_ne_assoc h.symm, zero_comp]

@[reassoc (attr := simp)]
lemma lift_row (f : ι → (Y' ⟶ X)) (i : ι) : u.lift f ≫ u.row i = f i := by
  rw [lift, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    rw [Category.assoc, u.col_row_ne h, comp_zero]

variable (v : Fixture ι X' Y')

def map (f : X ⟶ X') : Y ⟶ Y' := u.desc (fun i => f ≫ v.col i)

@[reassoc]
lemma col_map (f : X ⟶ X') (i : ι) :
    u.col i ≫ u.map v f = f ≫ v.col i :=
  u.col_desc _ _

@[reassoc]
lemma map_row (f : X ⟶ X') (i : ι) :
    u.map v f ≫ v.row i = u.row i ≫ f := by
  apply u.col_ext
  intro j
  rw [col_map_assoc]
  by_cases h : j = i
  · subst j
    simp
  · rw [v.col_row_ne h, u.col_row_ne_assoc h, comp_zero, zero_comp]

@[reassoc]
lemma map_comp {X'' Y'' : C} (w : Fixture ι X'' Y'') (f : X ⟶ X') (g : X' ⟶ X'') :
    u.map v f ≫ v.map w g = u.map w (f ≫ g) :=
  u.col_ext fun i => by rw [col_map_assoc, col_map, col_map, Category.assoc]

@[simp]
lemma map_id : u.map u (𝟙 _) = 𝟙 _ :=
  u.col_ext fun i => by rw [col_map, Category.id_comp, Category.comp_id]

@[simps]
def mapIso (e : X ≅ X') : Y ≅ Y' where
  hom := u.map v e.hom
  inv := v.map u e.inv
  hom_inv_id := by rw [map_comp, e.hom_inv_id, map_id]
  inv_hom_id := by rw [map_comp, e.inv_hom_id, map_id]

instance (f : X ⟶ X') [IsIso f] : IsIso (u.map v f) :=
  inferInstanceAs (IsIso (u.mapIso v (asIso f)).hom)

@[instance_reducible]
def bicone : Bicone (fun _ : ι => X) where
  pt := Y
  ι := u.col
  π := u.row
  ι_π i j := by
    split
    · subst j; exact u.col_row_self i
    · exact u.col_row_ne ‹_›

def isBilimit : u.bicone.IsBilimit :=
  isBilimitOfTotal _ u.total

@[simps]
def standard (ι : Type) [Fintype ι] (X : C) [HasBiproduct (fun _ : ι => X)] :
    Fixture ι X (⨁ fun _ : ι => X) where
  col := biproduct.ι _
  row := biproduct.π _
  col_row_self i := biproduct.ι_π_self _ i
  col_row_ne h := biproduct.ι_π_ne _ h
  total := biproduct.total

/-- Lift coordinates along a faithful functor if the constituent arrows lift. -/
@[simps]
def up (F : C ⥤ D) [F.Additive] [F.Faithful] (w : Fixture ι (F.obj X) (F.obj Y))
    (col : ι → (X ⟶ Y)) (row : ι → (Y ⟶ X))
    (hc : ∀ i, F.map (col i) = w.col i)
    (hr : ∀ i, F.map (row i) = w.row i) :
    Fixture ι X Y where
  col := col
  row := row
  col_row_self i := F.map_injective (by rw [F.map_comp, hc, hr, col_row_self, F.map_id])
  col_row_ne h := F.map_injective (by rw [F.map_comp, hc, hr, w.col_row_ne h, F.map_zero])
  total := F.map_injective (by
    rw [F.map_sum, F.map_id]
    simp only [F.map_comp, hc, hr, total])

end Fixture
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
