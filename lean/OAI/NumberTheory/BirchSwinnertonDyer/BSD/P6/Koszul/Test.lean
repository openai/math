module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import Mathlib.Basic.ENNReal.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
open CategoryTheory Limits
open SharedCat
open scoped ENNReal

/-- A target, as realized e.g. on disk germ modules. -/
structure Test (C : Type*) [Category C] [Abelian C] where
  X₁ : C
  X₂ : C
  X₃ : C
  d : X₁ ⟶ X₂
  e : X₂ ⟶ X₃
  P₁ : X₁ ⟶ X₁
  P₂ : X₂ ⟶ X₂
  P₃ : X₃ ⟶ X₃
  H : X₂ ⟶ X₁
  K : X₃ ⟶ X₂
  zero : d ≫ e = 0
  comm_d : d ≫ P₂ = P₁ ≫ d
  comm_e : e ≫ P₃ = P₂ ≫ e
  idem : (P₂ ≫ P₂) - P₂ = (H ≫ d) + (e ≫ K)

variable {C : Type*} [Category C] [Abelian C]

/-- Identity minus the given endomorphism. -/
def miss {X : C} (f : X ⟶ X) : X ⟶ X :=
  𝟙 X - f

namespace Test

/-- Intertwining map (we only ask for the commutation equations used in
the proof). -/
structure Hom (X Y : Test C) where
  f₁ : X.X₁ ⟶ Y.X₁
  f₂ : X.X₂ ⟶ Y.X₂
  f₃ : X.X₃ ⟶ Y.X₃
  naturality_d : X.d ≫ f₂ = f₁ ≫ Y.d
  naturality_e : X.e ≫ f₃ = f₂ ≫ Y.e
  naturality_P₂ : X.P₂ ≫ f₂ = f₂ ≫ Y.P₂
  naturality_P₁ : X.P₁ ≫ f₁ = f₁ ≫ Y.P₁
  naturality_H : X.H ≫ f₁ = f₂ ≫ Y.H

variable (X : Test C)

/-- Image of this map measures the cohomological image in the middle degree. -/
def charge : kernel X.e ⟶ cokernel X.d :=
  kernel.ι X.e ≫ X.P₂ ≫ cokernel.π X.d

/-- Length on this image. -/
def mass (L : Len C ℝ≥0∞) : ℝ≥0∞ :=
  L.rk X.charge

end Test

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Koszul
