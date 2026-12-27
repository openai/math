module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pi
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Tensor products of subobjects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open CategoryTheory Limits MonoidalCategory
open BSD.SharedCat

variable {C : Type*} [Category* C] [MonoidalCategory C] [HasImages C]

/-- Tensor product of two subobjects: the image of the tensor of their arrows. -/
protected def tensor {X Y : C} (A : Subobject X) (B : Subobject Y) :
    Subobject (X ⊗ Y) :=
  imageSubobject (A.arrow ⊗ₘ B.arrow)

@[gcongr]
theorem tensor_mono {X Y : C} {A A' : Subobject X} {B B' : Subobject Y}
    (h₁ : A ≤ A') (h₂ : B ≤ B') :
    A.tensor B ≤ A'.tensor B' := by
  unfold Subobject.tensor
  simpa using imageSubobject_comp_le
    (ofLE _ _ h₁ ⊗ₘ ofLE _ _ h₂) (A'.arrow ⊗ₘ B'.arrow)

variable {ι : Type*} [Finite ι] {X : ι → C}

/-- Tensor product of a finite family of subobjects. -/
def tensorAll (A : ∀ i, Subobject (X i)) :
    Subobject (tensorPi X) :=
  imageSubobject (tensorPi.map (fun i => (A i).arrow))

@[gcongr]
theorem tensorAll_mono {A B : ∀ i, Subobject (X i)} (h : ∀ i, A i ≤ B i) :
    tensorAll A ≤ tensorAll B := by
  unfold tensorAll
  simpa using imageSubobject_comp_le
    (tensorPi.map (fun i => ofLE _ _ (h i))) (tensorPi.map (fun i => (B i).arrow))

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject
