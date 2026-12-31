module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Biadditivity of tensor products
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [SemTensor C] {X X' Y Y' : C}
variable {ι : Type*}

/-- Additive homomorphism `(f ⊗ₐ ·)`. -/
def tMapLeft (f : Mor X X') (Y Y' : C) : Mor Y Y' →+ Mor (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  .mk' _ (tMap_add f)

/-- Additive homomorphism `(· ⊗ₐ g)`. -/
def tMapRight (X X' : C) (g : Mor Y Y') : Mor X X' →+ Mor (X ⊗ₒ Y) (X' ⊗ₒ Y') :=
  .mk' (· ⊗ₐ g) (fun _ _ => add_tMap _ _ g)

@[simp] theorem tMapLeft_apply (f : Mor X X') (g : Mor Y Y') :
    tMapLeft f Y Y' g = f ⊗ₐ g := rfl

@[simp] theorem tMapRight_apply (f : Mor X X') (g : Mor Y Y') :
    tMapRight X X' g f = f ⊗ₐ g := rfl

@[simp] theorem zero_tMap (X X' : C) (g : Mor Y Y') :
    (0 : Mor X X') ⊗ₐ g = 0 :=
  map_zero (tMapRight X X' g)

@[simp] theorem tMap_zero (f : Mor X X') (Y Y' : C) :
    f ⊗ₐ (0 : Mor Y Y') = 0 :=
  map_zero (tMapLeft f Y Y')

theorem neg_tMap (f : Mor X X') (g : Mor Y Y') :
    (-f) ⊗ₐ g = -(f ⊗ₐ g) :=
  map_neg (tMapRight X X' g) f

theorem tMap_neg (f : Mor X X') (g : Mor Y Y') :
    f ⊗ₐ (-g) = -(f ⊗ₐ g) :=
  map_neg (tMapLeft f Y Y') g

theorem sub_tMap (f f' : Mor X X') (g : Mor Y Y') :
    (f - f') ⊗ₐ g = f ⊗ₐ g - f' ⊗ₐ g :=
  map_sub (tMapRight X X' g) f f'

theorem tMap_sub (f : Mor X X') (g g' : Mor Y Y') :
    f ⊗ₐ (g - g') = f ⊗ₐ g - f ⊗ₐ g' :=
  map_sub (tMapLeft f Y Y') g g'

theorem sum_tMap (s : Finset ι) (f : ι → Mor X X') (g : Mor Y Y') :
    (∑ i ∈ s, f i) ⊗ₐ g = ∑ i ∈ s, f i ⊗ₐ g :=
  map_sum (tMapRight X X' g) f s

theorem tMap_sum (f : Mor X X') (s : Finset ι) (g : ι → Mor Y Y') :
    f ⊗ₐ (∑ i ∈ s, g i) = ∑ i ∈ s, f ⊗ₐ g i :=
  map_sum (tMapLeft f Y Y') g s

theorem finsum_tMap [Finite ι] (f : ι → Mor X X') (g : Mor Y Y') :
    (∑ᶠ i, f i) ⊗ₐ g = ∑ᶠ i, f i ⊗ₐ g :=
  (tMapRight X X' g).map_finsum (f := f) (Set.toFinite _)

theorem tMap_finsum [Finite ι] (f : Mor X X') (g : ι → Mor Y Y') :
    f ⊗ₐ (∑ᶠ i, g i) = ∑ᶠ i, f ⊗ₐ g i :=
  (tMapLeft f Y Y').map_finsum (f := g) (Set.toFinite _)

end OAI.CategoryTheory.Langlands
