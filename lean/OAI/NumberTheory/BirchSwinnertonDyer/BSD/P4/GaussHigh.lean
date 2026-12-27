module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GaussImpl.GaussImpl

/-! # Gaussian operations on the low alphabet -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

namespace Coeff
variable {A : Coeff}

lemma KTrivial.isLow (h : A.KTrivial) : A.IsLow := by
  exact GaussImpl.isLow h

lemma IsLow.gauss (h : A.IsLow) : A.gauss.IsLow := by
  exact GaussImpl.gauss_low h

end Coeff

namespace Primary

lemma low_invol (ι : Shape) (M : Matrix ι ι ℤ) (hM : M * M = 1) :
    (invol ι M hM).Low :=
  (Coeff.kTrivial_invol ι M hM).isLow

lemma low_template (A : Coeff) : (template A).Low :=
  A.kTrivial_template.isLow

lemma low_sign : sign.Low := Coeff.kTrivial_sign.isLow

lemma Low.gauss {A : Primary} (h : A.Low) : A.gauss.Low := h.isLow.gauss

@[simp] lemma height_invol (ι : Shape) (M : Matrix ι ι ℤ) (hM : M * M = 1) :
    (invol ι M hM).height = 1 := (low_invol ι M hM).height

@[simp] lemma height_template (A : Coeff) : (template A).height = 1 :=
  (low_template A).height

@[simp] lemma height_sign : sign.height = 1 := low_sign.height

@[simp] lemma height_gauss (A : Primary) : A.gauss.height = A.height := by
  have aux (B : Primary) : B.gauss.height ≤ B.height :=
    B.gauss.height_le B.one_le_height B.height_spec.gauss
  exact le_antisymm (aux A) (by simpa only [gauss_gauss] using aux A.gauss)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
