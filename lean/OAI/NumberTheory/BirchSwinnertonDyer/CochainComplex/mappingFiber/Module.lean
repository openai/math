module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Element API for mapping fibers over modules
-/

@[expose] public section

noncomputable section

universe u v

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
open _root_.CochainComplex
open CategoryTheory

variable {R : Type u} [Ring R]
variable {X Y : CochainComplex (ModuleCat.{v} R) ℤ} (φ : X ⟶ Y)

section
variable (i j : ℤ) (h : j + 1 = i)

/-- Pair constructor in a mapping fiber. -/
def pair (x : X.X i) (y : Y.X j) : (mappingFiber φ).X i :=
  inl φ i x + inr φ i j h y

variable (x : X.X i) (y : Y.X j)

@[simp] lemma fst_inl : fst φ i (inl φ i x) = x :=
  ConcreteCategory.congr_hom (inl_fst φ i) x

@[simp] lemma snd_inl : snd φ i j h (inl φ i x) = 0 :=
  ConcreteCategory.congr_hom (inl_snd φ i j h) x

@[simp] lemma fst_inr : fst φ i (inr φ i j h y) = 0 :=
  ConcreteCategory.congr_hom (inr_fst φ i j h) y

@[simp] lemma snd_inr : snd φ i j h (inr φ i j h y) = y :=
  ConcreteCategory.congr_hom (inr_snd φ i j h) y

@[simp] lemma fst_pair : fst φ i (pair φ i j h x y) = x := by
  simp [pair]

@[simp] lemma snd_pair : snd φ i j h (pair φ i j h x y) = y := by
  simp [pair]

@[simp] lemma pair_eta (z : (mappingFiber φ).X i) :
    pair φ i j h (fst φ i z) (snd φ i j h z) = z :=
  ConcreteCategory.congr_hom (total φ i j h) z

lemma element_ext {z z' : (mappingFiber φ).X i}
    (h₁ : fst φ i z = fst φ i z') (h₂ : snd φ i j h z = snd φ i j h z') :
    z = z' := by rw [← pair_eta φ i j h z, h₁, h₂, pair_eta]

lemma pair_zero_zero : pair φ i j h 0 0 = 0 := by simp [pair]

lemma pair_add (x' : X.X i) (y' : Y.X j) :
    pair φ i j h (x + x') (y + y') = pair φ i j h x y + pair φ i j h x' y' := by
  apply element_ext φ i j h <;> simp

lemma pair_sub (x' : X.X i) (y' : Y.X j) :
    pair φ i j h (x - x') (y - y') = pair φ i j h x y - pair φ i j h x' y' := by
  apply element_ext φ i j h <;> simp

lemma pair_neg :
    pair φ i j h (-x) (-y) = - pair φ i j h x y := by
  apply element_ext φ i j h <;> simp

lemma pair_smul (r : R) :
    pair φ i j h (r • x) (r • y) = r • pair φ i j h x y := by
  apply element_ext φ i j h <;> simp

@[simp] lemma pair_eq_zero :
    pair φ i j h x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro H
    constructor
    · rw [← fst_pair φ i j h x y, H, map_zero]
    · rw [← snd_pair φ i j h x y, H, map_zero]
  · rintro ⟨rfl, rfl⟩
    exact pair_zero_zero _ _ _ _

/-- Linear decomposition of the mapping fiber term. -/
def termEquiv : (mappingFiber φ).X i ≃ₗ[R] X.X i × Y.X j where
  toFun z := (fst φ i z, snd φ i j h z)
  invFun z := pair φ i j h z.1 z.2
  left_inv _ := pair_eta _ _ _ _ _
  right_inv _ := by simp
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

@[simp] lemma termEquiv_apply (z) :
    termEquiv φ i j h z = (fst φ i z, snd φ i j h z) := rfl

@[simp] lemma termEquiv_symm_apply (z) :
    (termEquiv φ i j h).symm z = pair φ i j h z.1 z.2 := rfl

/-- Pack the two projections into a paired case, e.g. `obtain ⟨x, y, rfl⟩ := exists_pair ...`. -/
lemma exists_pair (z : (mappingFiber φ).X i) : ∃ x y, z = pair φ i j h x y :=
  ⟨_, _, (pair_eta φ i j h z).symm⟩

end

@[simp] lemma fst_d (i k : ℤ) (z : (mappingFiber φ).X i) :
    fst φ k ((mappingFiber φ).d i k z) = X.d i k (fst φ i z) :=
  ConcreteCategory.congr_hom (d_fst φ i k) z

lemma snd_d (i k j : ℤ) (h : i + 1 = k) (h' : j + 1 = i) (z : (mappingFiber φ).X i) :
    snd φ k i h ((mappingFiber φ).d i k z) =
      φ.f i (fst φ i z) - Y.d j i (snd φ i j h' z) :=
  ConcreteCategory.congr_hom (d_snd φ i k j h h') z

lemma d_pair (i k j : ℤ) (h : i + 1 = k) (h' : j + 1 = i) (x) (y) :
    (mappingFiber φ).d i k (pair φ i j h' x y) =
      pair φ k i h (X.d i k x) (φ.f i x - Y.d j i y) := by
  apply element_ext φ k i h <;> simp [snd_d φ i k j h h']

section
variable {X' Y' : CochainComplex (ModuleCat.{v} R) ℤ} (ψ : X' ⟶ Y')
  (a : X ⟶ X') (b : Y ⟶ Y') (h : a ≫ ψ = φ ≫ b)
  (i j : ℤ) (h' : j + 1 = i)

@[simp] lemma fst_map_f (z) :
    fst ψ i ((map φ ψ a b h).f i z) = a.f i (fst φ i z) :=
  ConcreteCategory.congr_hom (map_f_fst φ ψ a b h i) z

@[simp] lemma snd_map_f (z) :
    snd ψ i j h' ((map φ ψ a b h).f i z) = b.f j (snd φ i j h' z) :=
  ConcreteCategory.congr_hom (map_f_snd φ ψ a b h i j h') z

lemma map_f_pair (x) (y) :
    (map φ ψ a b h).f i (pair φ i j h' x y) =
      pair ψ i j h' (a.f i x) (b.f j y) := by
  apply element_ext ψ i j h' <;> simp

end
end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
