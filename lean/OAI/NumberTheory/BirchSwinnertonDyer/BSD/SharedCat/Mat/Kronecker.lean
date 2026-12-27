module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mat

/-!
# Kronecker products of matrices

In the column convention, `kron f g` amounts to applying `g` to the second index
and then `f` to the first. For two sets of mutually commuting coefficients,
this gives a bifunctor; see `tensor`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.SharedCat.Mat

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

/-- The product basis. -/
abbrev prod (X Y : Mat R) : Mat R := .of (X × Y)

section

variable {X Y X' Y' X'' Y'' : Mat R}

/-- Kronecker product, f acting on the first index after g acts on the second. -/
def kron (f : X ⟶ X') (g : Y ⟶ Y') : X.prod Y ⟶ X'.prod Y' :=
  ⟨Matrix.of fun i j => f.mat i.1 j.1 * g.mat i.2 j.2⟩

@[simp] theorem kron_mat_apply (f : X ⟶ X') (g : Y ⟶ Y') (i j) :
    (kron f g).mat i j = f.mat i.1 j.1 * g.mat i.2 j.2 := rfl

@[simp] theorem kron_zero (f : X ⟶ X') :
    kron f (0 : Y ⟶ Y') = 0 := by ext; simp

@[simp] theorem zero_kron (g : Y ⟶ Y') :
    kron (0 : X ⟶ X') g = 0 := by ext; simp

@[simp] theorem kron_add (f : X ⟶ X') (g g' : Y ⟶ Y') :
    kron f (g + g') = kron f g + kron f g' := by ext; simp [mul_add]

@[simp] theorem add_kron (f f' : X ⟶ X') (g : Y ⟶ Y') :
    kron (f + f') g = kron f g + kron f' g := by ext; simp [add_mul]

@[simp] theorem kron_id (X Y : Mat R) :
    kron (𝟙 X) (𝟙 Y) = 𝟙 (X.prod Y) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = k <;> simp [Matrix.one_apply, h]

theorem kron_comp_kron
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'')
    (h : ∀ i j k l, Commute (f.mat i j) (g'.mat k l)) :
    kron f g ≫ kron f' g' = kron (f ≫ f') (g ≫ g') := by
  ext i j
  simp only [comp_mat, kron_mat_apply, Matrix.mul_apply,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  simp only [mul_assoc]
  rw [(h k j.1 i.2 l).left_comm]

private theorem id_comm (X : Mat R) (i j) (r : R) :
    Commute ((𝟙 X : X ⟶ X).mat i j) r := by
  simp only [id_mat, Matrix.one_apply]
  split
  · exact Commute.one_left _
  · exact Commute.zero_left _

@[reassoc]
theorem kron_id_comp (f : X ⟶ X') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    kron (𝟙 X) g ≫ kron f g' = kron f (g ≫ g') := by
  rw [kron_comp_kron _ _ _ _ (fun _ _ _ _ => id_comm ..), Category.id_comp]

@[reassoc]
theorem comp_kron_id (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') :
    kron f g ≫ kron f' (𝟙 Y') = kron (f ≫ f') g := by
  rw [kron_comp_kron _ _ _ _ (fun _ _ _ _ => (id_comm ..).symm), Category.comp_id]

theorem prolong_kron (φ : R →+* S) (f : X ⟶ X') (g : Y ⟶ Y') :
    (prolong φ).map (kron f g) = kron ((prolong φ).map f) ((prolong φ).map g) := by
  ext
  simp

/-- Kronecker left factor variable, fixed right object. -/
@[instance_reducible, simps obj map]
def tensorRight (Y : Mat R) : Mat R ⥤ Mat R where
  obj X := X.prod Y
  map f := kron f (𝟙 Y)
  map_id _ := kron_id ..
  map_comp _ _ := (comp_kron_id ..).symm

instance (Y : Mat R) : (tensorRight Y).Additive where
  map_add := add_kron ..

/-- Kronecker right factor variable, fixed left object. -/
@[instance_reducible, simps obj map]
def tensorLeft (X : Mat R) : Mat R ⥤ Mat R where
  obj Y := X.prod Y
  map g := kron (𝟙 X) g
  map_id _ := kron_id ..
  map_comp _ _ := (kron_id_comp ..).symm

instance (X : Mat R) : (tensorLeft X).Additive where
  map_add := kron_add ..

theorem kron_interchange (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ i j k l, Commute (f.mat i j) (g.mat k l)) :
    kron (𝟙 X) g ≫ kron f (𝟙 Y') = kron f (𝟙 Y) ≫ kron (𝟙 X') g := by
  rw [kron_id_comp, Category.comp_id, kron_comp_kron _ _ _ _ h,
      Category.comp_id, Category.id_comp]

end

variable (φ : R →+* T) (ψ : S →+* T) (h : ∀ x y, Commute (φ x) (ψ y))
variable {X X' : Mat R} {Y Y' : Mat S}

/-- Tensor bifunctor, for rings with mutually commuting maps to a common ring. -/
@[instance_reducible]
def tensor : Mat R ⥤ Mat S ⥤ Mat T where
  obj X := prolong ψ ⋙ tensorLeft ((prolong φ).obj X)
  map f := {
    app Y := kron ((prolong φ).map f) (𝟙 ((prolong ψ).obj Y))
    naturality _ _ g := kron_interchange ((prolong φ).map f) ((prolong ψ).map g)
      (fun _ _ _ _ => h _ _)
  }
  map_id X := by
    ext Y : 2
    exact (prolong φ ⋙ tensorRight ((prolong ψ).obj Y)).map_id X
  map_comp f f' := by
    ext Y : 2
    exact (prolong φ ⋙ tensorRight ((prolong ψ).obj Y)).map_comp f f'

theorem tensor_obj (X : Mat R) :
    (tensor φ ψ h).obj X = prolong ψ ⋙ tensorLeft ((prolong φ).obj X) := rfl

theorem tensor_flip_obj (Y : Mat S) :
    (tensor φ ψ h).flip.obj Y = prolong φ ⋙ tensorRight ((prolong ψ).obj Y) := rfl

instance (X : Mat R) : ((tensor φ ψ h).obj X).Additive := by
  rw [tensor_obj]
  infer_instance

instance (Y : Mat S) : ((tensor φ ψ h).flip.obj Y).Additive := by
  rw [tensor_flip_obj]
  infer_instance

theorem tensor_kron (f : X ⟶ X') (g : Y ⟶ Y') :
    ((tensor φ ψ h).obj X).map g ≫ ((tensor φ ψ h).map f).app Y' =
      kron ((prolong φ).map f) ((prolong ψ).map g) := by
  simpa only [Category.comp_id] using!
    kron_id_comp ((prolong φ).map f) ((prolong ψ).map g) (𝟙 _)

end BSD.SharedCat.Mat

end OAI.NumberTheory.BirchSwinnertonDyer
