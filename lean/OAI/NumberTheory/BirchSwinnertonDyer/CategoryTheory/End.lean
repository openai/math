module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Algebra.Hom

/-!
# Explicit conversion between End X and Hom

To limit type mismatches in goals under instances transparency, use
`a.coeHom` and `End.coeEnd f` explicitly. These are like
`End.asHom`, `End.of`, but semireducible.

Recommended to use these *and remove the simp lemmas rewriting terms
of type `End X` as terms of type `X ⟶ X`*, with

```
attribute [-simp] End.one_def End.mul_def
```

in the relevant section(s). Then simp pushes `coeHom` inward through
operations. Without removing the lemmas, simp on e.g.
`(a*b).coeHom` may create instances-opacity type mismatches.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory

attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] {X : C}

namespace End
open _root_.CategoryTheory.End

/-- Explicit conversion into Hom. -/
def coeHom (a : End X) : X ⟶ X := a

/-- Explicit conversion from Hom. -/
def coeEnd (f : X ⟶ X) : End X := f

@[simp] lemma coeHom_coeEnd (f : X ⟶ X) : (coeEnd f).coeHom = f := rfl
@[simp↓] lemma coeEnd_coeHom (a : End X) : coeEnd a.coeHom = a := rfl

lemma coeHom_injective : Function.Injective (coeHom (X := X)) :=
  fun _ _ h ↦ congrArg coeEnd h

lemma coeEnd_injective : Function.Injective (coeEnd (X := X)) :=
  fun _ _ h ↦ congrArg coeHom h

@[simp] lemma coeHom_one : (1 : End X).coeHom = 𝟙 _ := rfl
@[simp] lemma coeHom_mul (a b : End X) :
    (a * b).coeHom = b.coeHom ≫ a.coeHom := rfl

lemma coeEnd_id : coeEnd (𝟙 X) = 1 := rfl
lemma coeEnd_comp (f g : X ⟶ X) : coeEnd (f ≫ g) = coeEnd g * coeEnd f := rfl

lemma isUnit_iff (a : End X) : IsUnit a ↔ IsIso a.coeHom :=
  isUnit_iff_isIso a

variable [Preadditive C]

@[simp] lemma coeHom_zero : (0 : End X).coeHom = 0 := rfl
@[simp] lemma coeHom_add (a b : End X) :
    (a + b).coeHom = a.coeHom + b.coeHom := rfl
@[simp] lemma coeHom_neg (a : End X) : (-a).coeHom = -a.coeHom := rfl
@[simp] lemma coeHom_sub (a b : End X) :
    (a - b).coeHom = a.coeHom - b.coeHom := rfl

/-- Additive equivalence between End X and Hom. -/
def coeHomEquiv (X : C) : End X ≃+ (X ⟶ X) where
  toFun := coeHom
  invFun := coeEnd
  left_inv := coeEnd_coeHom
  right_inv := coeHom_coeEnd
  map_add' := coeHom_add

@[simp] lemma coeHom_sum {ι : Type*} (s : Finset ι) (a : ι → End X) :
    (∑ i ∈ s, a i).coeHom = ∑ i ∈ s, (a i).coeHom :=
  map_sum (coeHomEquiv X) a s

lemma coeEnd_zero : coeEnd (0 : X ⟶ X) = 0 := rfl
lemma coeEnd_add (f g : X ⟶ X) : coeEnd (f + g) = coeEnd f + coeEnd g := rfl
lemma coeEnd_neg (f : X ⟶ X) : coeEnd (-f) = -coeEnd f := rfl
lemma coeEnd_sub (f g : X ⟶ X) : coeEnd (f - g) = coeEnd f - coeEnd g := rfl
lemma coeEnd_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X)) :
    coeEnd (∑ i ∈ s, f i) = ∑ i ∈ s, coeEnd (f i) :=
  map_sum (coeHomEquiv X).symm f s

variable {R : Type*}

section
variable [Semiring R] [Linear R C]

@[simp] lemma coeHom_smul (r : R) (a : End X) : (r • a).coeHom = r • a.coeHom := rfl
lemma coeEnd_smul (r : R) (f : X ⟶ X) : coeEnd (r • f) = r • coeEnd f := rfl

end

@[simp] lemma coeHom_algebraMap [CommSemiring R] [Linear R C] (r : R) :
    (algebraMap R (End X) r).coeHom = r • 𝟙 _ := rfl

@[simp] lemma coeHom_natCast (n : ℕ) : (n : End X).coeHom = n • 𝟙 _ := by
  rw [← nsmul_one]
  rfl

@[simp] lemma coeHom_intCast (n : ℤ) : (n : End X).coeHom = n • 𝟙 _ := by
  rw [← zsmul_one]
  rfl

@[simp] lemma coeHom_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : End X).coeHom = n • 𝟙 _ := coeHom_natCast n

end End

namespace Functor
open _root_.CategoryTheory.Functor

variable {D : Type*} [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

/-- Ring homomorphism between endomorphism rings. -/
def mapEndRingHom (X : C) : End X →+* End (F.obj X) where
  toFun a := End.coeEnd (F.map a.coeHom)
  map_one' := End.coeHom_injective (F.map_id X)
  map_mul' a b := End.coeHom_injective (F.map_comp b.coeHom a.coeHom)
  map_zero' := End.coeHom_injective (F.map_zero _ _)
  map_add' := fun _ _ ↦ End.coeHom_injective (F.map_add ..)

@[simp] lemma mapEndRingHom_coeHom (a : End X) :
    (F.mapEndRingHom X a).coeHom = F.map a.coeHom := rfl

variable (R : Type*) [CommSemiring R] [CategoryTheory.Linear R C]
  [CategoryTheory.Linear R D] [F.Linear R]

/-- Algebra homomorphism between endomorphism rings. -/
def mapEndAlgHom (X : C) : End X →ₐ[R] End (F.obj X) :=
  { F.mapEndRingHom X with
    commutes' r := End.coeHom_injective (by simp) }

@[simp] lemma mapEndAlgHom_coeHom (a : End X) :
    (F.mapEndAlgHom R X a).coeHom = F.map a.coeHom := rfl

end Functor

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory
