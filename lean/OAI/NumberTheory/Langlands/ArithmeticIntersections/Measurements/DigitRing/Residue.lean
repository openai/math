module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ring

/-!
# Residue algebra

P1 measurements:W. Quotient by J of vectors all whose digits have strictly
positive depth. Instead of identifying with another Witt ring, the properties
of interest (regularity of p, reduced modulo p) will follow directly from
the depth filtration.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace DigitRing

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]

variable (p A)

private def quietIdeal : Ideal (DigitRing p A) :=
  Ideal.span {x | ∀ k, 0 < depth k x}

local notation "Q" => DigitRing p A ⧸ quietIdeal p A

public section

/-- Quotient by J of measurements:W. -/
def Residue : Type 1 := Q

@[no_expose] instance : CommRing (Residue p A) :=
  (inferInstance : CommRing Q)

@[no_expose] instance : Algebra (DigitRing p A) (Residue p A) :=
  (inferInstance : Algebra (DigitRing p A) Q)

@[no_expose] instance : Algebra (AinfC p) (Residue p A) :=
  (inferInstance : Algebra (AinfC p) Q)

@[no_expose] instance : Algebra ℤ_[p] (Residue p A) :=
  (inferInstance : Algebra ℤ_[p] Q)

instance : IsScalarTower (AinfC p) (DigitRing p A) (Residue p A) :=
  (inferInstance : IsScalarTower (AinfC p) (DigitRing p A) Q)

instance : IsScalarTower ℤ_[p] (DigitRing p A) (Residue p A) :=
  (inferInstance : IsScalarTower ℤ_[p] (DigitRing p A) Q)

instance : IsScalarTower ℤ_[p] (AinfC p) (Residue p A) :=
  (inferInstance : IsScalarTower ℤ_[p] (AinfC p) Q)

variable {p A}

abbrev residue : DigitRing p A →+* Residue p A :=
  algebraMap _ _

lemma residue_surjective :
    Function.Surjective (residue (p := p) (A := A)) :=
  Ideal.Quotient.mk_surjective

end
end DigitRing
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
