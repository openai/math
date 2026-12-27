module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Gauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GaussImpl.GaussImpl

/-! Gaussian operations within the primaries. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4

namespace Coeff
variable {A : Coeff}

theorem KTrivial.drWeights (h : A.KTrivial) : A.DRWeights 0 0 := by
  exact GaussImpl.drWeights h

theorem KTrivial.goodAt (h : A.KTrivial) {p : Nat.Primes} (hp : (p : ℕ) ≠ 2) : A.GoodAt p := by
  exact GaussImpl.goodAt h hp

theorem KTrivial.isPrimary (h : A.KTrivial) : A.IsPrimary := by
  exact GaussImpl.isPrimary h

theorem DRWeights.gauss {a b : ℤ} (h : A.DRWeights a b) : A.gauss.DRWeights a b := by
  have := (h.tensor kTrivial_sign.drWeights).of_iso (tensorSignIso A)
  rwa [add_zero, add_zero] at this

theorem GoodAt.gauss {p : Nat.Primes} (h : A.GoodAt p) (hp : (p : ℕ) ≠ 2) :
    A.gauss.GoodAt p :=
  (h.tensor (kTrivial_sign.goodAt hp)).of_iso (tensorSignIso A)

theorem IsPrimary.gauss (h : A.IsPrimary) : A.gauss.IsPrimary := by
  exact GaussImpl.gauss h

end Coeff

namespace Primary

@[instance_reducible]
def invol (ι : Shape) (M : Matrix ι ι ℤ) (hM : M * M = 1) : Primary :=
  ⟨_, (Coeff.kTrivial_invol ι M hM).isPrimary⟩

@[instance_reducible]
def template (A : Coeff) : Primary :=
  ⟨A.template, A.kTrivial_template.isPrimary⟩

@[instance_reducible]
def gauss (V : Primary) : Primary :=
  ⟨V.obj.gauss, V.property.gauss⟩

@[instance_reducible]
def sign : Primary := ⟨Coeff.sign, Coeff.kTrivial_sign.isPrimary⟩

@[simp] theorem invol_obj (ι : Shape) (M : Matrix ι ι ℤ) (hM : M * M = 1) :
    (invol ι M hM).obj = Coeff.invol ι M hM := rfl

@[simp] theorem template_obj (A : Coeff) : (template A).obj = A.template := rfl

@[simp] theorem gauss_obj (V : Primary) : V.gauss.obj = V.obj.gauss := rfl

@[simp] theorem sign_obj : sign.obj = Coeff.sign := rfl

theorem gauss_gauss (V : Primary) : V.gauss.gauss = V :=
  ObjectProperty.FullSubcategory.ext V.obj.gauss_gauss

end BSD.P4.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
