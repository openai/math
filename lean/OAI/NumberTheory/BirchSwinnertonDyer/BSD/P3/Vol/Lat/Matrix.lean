module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import Mathlib.Data.Matrix.Mul

/-!
# Matrix maps between lattice powers
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

attribute [-simp] End.one_def End.mul_def

variable {P : Probe.{u}} [P.Saturated] {X : Lat P}
variable {I J K : Type}

section Finite

variable [Finite I] [Finite J]

/-- The power by a finite shape. -/
abbrev power (X : Lat P) (I : Type) [Finite I] : Lat P := pi fun _ : I => X

def matrixPi (A : Matrix I J (End X)) : X.power J ⟶ X.power I :=
  liftPi fun i => descPi fun j => (A i j).coeHom

@[reassoc (attr := simp)]
theorem matrixPi_entry (A : Matrix I J (End X)) (i : I) (j : J) :
    ι _ j ≫ matrixPi A ≫ π _ i = (A i j).coeHom := by
  simp [matrixPi]

theorem eq_matrixPi_iff (f : X.power J ⟶ X.power I) (A : Matrix I J (End X)) :
    f = matrixPi A ↔ ∀ i j, ι _ j ≫ f ≫ π _ i = (A i j).coeHom :=
  ⟨by rintro rfl; simp, fun h => pi_ext fun i => pi_ext' (fun j => by simp [h])⟩

@[simp] theorem integral_matrixPi (A : Matrix I J (End X)) :
    (matrixPi A).Integral ↔ ∀ i j, (A i j).coeHom.Integral := by
  simp [matrixPi]

@[simp] theorem matrixPi_zero :
    matrixPi (0 : Matrix I J (End X)) = 0 := by
  symm; simp [eq_matrixPi_iff]

theorem matrixPi_add (A B : Matrix I J (End X)) :
    matrixPi (A+B) = matrixPi A + matrixPi B := by
  symm; simp [eq_matrixPi_iff]

@[simp] theorem matrixPi_one [DecidableEq I] :
    matrixPi (1 : Matrix I I (End X)) = 𝟙 _ := by
  symm
  rw [eq_matrixPi_iff]
  intro i j
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

def matrixPiEquiv : Matrix I J (End X) ≃+ (X.power J ⟶ X.power I) where
  toFun := matrixPi
  invFun f := .of fun i j => End.coeEnd (ι (fun _ : J => X) j ≫ f ≫ π _ i)
  left_inv A := by ext : 2; simp
  right_inv f := by symm; simp [eq_matrixPi_iff]
  map_add' := matrixPi_add

theorem matrixPi_injective : Function.Injective (matrixPi (X := X) (I := I) (J := J)) :=
  matrixPiEquiv.injective

end Finite

theorem matrixPi_mul [Finite I] [Fintype J] [Finite K]
    (A : Matrix I J (End X)) (B : Matrix J K (End X)) :
    matrixPi (A * B) = matrixPi B ≫ matrixPi A := by
  symm
  rw [eq_matrixPi_iff]
  intro i k
  rw [← Category.comp_id (matrixPi B), ← pi_total]
  simp [Preadditive.sum_comp, Preadditive.comp_sum, Matrix.mul_apply]

def matrixPiRingEquiv [Fintype I] [DecidableEq I] :
    Matrix I I (End X) ≃+* End (X.power I) where
  __ := matrixPiEquiv (I := I) (J := I) (X := X)
  map_mul' := matrixPi_mul

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
