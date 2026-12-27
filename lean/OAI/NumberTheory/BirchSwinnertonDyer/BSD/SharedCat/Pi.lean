module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic

/-!
# Tensor product over a finite index type

`tensorPi X` denotes the tensor product of the family `X` over a `Finite`
indexing type (in any universe). The choice of enumeration is arbitrary;
this construction is mainly intended for use in a symmetric monoidal category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {ι : Type*}

/-- Tensor a family according to a list of indices. -/
def tensorList (X : ι → C) : List ι → C
  | [] => 𝟙_ C
  | i :: s => X i ⊗ tensorList X s

namespace tensorList

variable {X Y Z : ι → C}

/-- Tensor a family of morphisms. -/
def map (f : ∀ i, X i ⟶ Y i) : (s : List ι) → tensorList X s ⟶ tensorList Y s
  | [] => 𝟙 (𝟙_ C)
  | i :: s => f i ⊗ₘ map f s

@[simp]
theorem map_id (X : ι → C) (s : List ι) :
    map (fun i => 𝟙 (X i)) s = 𝟙 _ := by
  induction s with
  | nil => rfl
  | cons i s ih =>
      change 𝟙 (X i) ⊗ₘ map (fun i => 𝟙 (X i)) s = 𝟙 _
      rw [ih, id_tensorHom_id]

@[reassoc]
theorem map_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) (s : List ι) :
    map (fun i => f i ≫ g i) s = map f s ≫ map g s := by
  induction s with
  | nil =>
      change 𝟙 (𝟙_ C) = 𝟙 _ ≫ 𝟙 _
      rw [Category.id_comp]
  | cons i s ih =>
      change (f i ≫ g i) ⊗ₘ map (fun i => f i ≫ g i) s =
        (f i ⊗ₘ map f s) ≫ (g i ⊗ₘ map g s)
      rw [ih, tensorHom_comp_tensorHom]

end tensorList

variable [Finite ι]

namespace tensorPi

variable (ι) in
/-- An arbitrary enumeration of the index type. -/
def indices : List ι :=
  letI := Fintype.ofFinite ι
  Finset.univ.toList

@[simp]
theorem mem_indices (i : ι) : i ∈ indices ι := by
  let := Fintype.ofFinite ι
  simp [indices]

theorem indices_nodup : (indices ι).Nodup :=
  Finset.nodup_toList _

end tensorPi

/-- Tensor a family, according to an arbitrary enumeration of `ι`. -/
def tensorPi (X : ι → C) : C := tensorList X (tensorPi.indices ι)

namespace tensorPi

variable {X Y Z : ι → C}

/-- Tensor a family of morphisms. -/
def map (f : ∀ i, X i ⟶ Y i) : tensorPi X ⟶ tensorPi Y :=
  tensorList.map f (indices ι)

@[simp]
theorem map_id (X : ι → C) : map (fun i => 𝟙 (X i)) = 𝟙 _ :=
  tensorList.map_id _ _

@[reassoc]
theorem map_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    map (fun i => f i ≫ g i) = map f ≫ map g :=
  tensorList.map_comp ..

@[reassoc (attr := simp)]
theorem map_map (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    map f ≫ map g = map (fun i => f i ≫ g i) :=
  (map_comp f g).symm

/-- Tensor a family of isomorphisms. -/
@[simps]
def mapIso (e : ∀ i, X i ≅ Y i) : tensorPi X ≅ tensorPi Y where
  hom := map (fun i => (e i).hom)
  inv := map (fun i => (e i).inv)

instance (f : ∀ i, X i ⟶ Y i) [∀ i, IsIso (f i)] : IsIso (map f) :=
  (mapIso (fun i => asIso (f i))).isIso_hom

variable (ι C) in
/-- Tensor product functor. -/
@[simps]
def functor : (ι → C) ⥤ C where
  obj := tensorPi
  map := map
  map_id := map_id
  map_comp := map_comp

end tensorPi
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
