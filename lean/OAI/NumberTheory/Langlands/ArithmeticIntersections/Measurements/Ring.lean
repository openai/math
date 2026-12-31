module

public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Digit algebras

P1 measurements:W. `DigitRing p A` is the carrier of the spectral Witt algebra,
an opaque synonym for `Ainf p A`. The structure interacts with cells via all
Frobenius-twisted ghost maps (`theta`).

No perfectoidness or surjectivity of theta is required.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped ENNReal

variable (p : ℕ) [Fact p.Prime] (A : Type 1) [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]

omit [NormPowClass A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A] in
/-- Implementation detail: use restriction along ℚp→Cp to form the tilt of A. -/
public abbrev digitQp : NormedAlgebra ℚ_[p] A :=
  NormedAlgebra.restrictScalars _ (Cp p) A

attribute [local instance 1] digitQp

public section

/-- Digit algebra W = Ainf(A) of measurements:W. -/
def DigitRing : Type 1 := Ainf p A

namespace DigitRing

@[no_expose] instance : CommRing (DigitRing p A) :=
  (inferInstance : CommRing (Ainf p A))

@[no_expose] instance : Algebra (AinfC p) (DigitRing p A) :=
  (inferInstance : Algebra (AinfC p) (Ainf p A))

@[no_expose] instance : Algebra ℤ_[p] (DigitRing p A) :=
  (inferInstance : Algebra ℤ_[p] (Ainf p A))

instance : IsScalarTower ℤ_[p] (AinfC p) (DigitRing p A) :=
  (inferInstance : IsScalarTower ℤ_[p] (AinfC p) (Ainf p A))

variable {p A}

/-- Frobenius automorphism. -/
def phi : DigitRing p A ≃+* DigitRing p A :=
  (Witt.frob : Ainf p A ≃+* Ainf p A)

/-- Untilting map to A. -/
def theta : DigitRing p A →+* A :=
  (unitBall A).subtype.comp (Ainf.theta p A)

/-- Twisted untilting maps (`θ_i`). -/
@[expose] def ghost (i : ℤ) : DigitRing p A →+* A :=
  theta.comp (phi ^ i).toRingHom

@[simp] lemma ghost_zero : ghost (p := p) (A := A) 0 = theta := by
  unfold ghost; rw [zpow_zero]; rfl

lemma ghost_phi_zpow (i j : ℤ) (x : DigitRing p A) :
    ghost i ((phi ^ j) x) = ghost (i + j) x := by
  unfold ghost; rw [zpow_add]; rfl

variable (p) in
/-- Lift of an idempotent, totalized (zero if no Witt vector has all ghosts x). -/
@[expose] def idem (x : A) : DigitRing p A := by
  classical
  exact if h : ∃ w : DigitRing p A, ∀ i, ghost i w = x then h.choose else 0

/-- Depth through k digits, natural log units, nonnegative, possibly infinite. -/
def depth (k : ℕ) (w : DigitRing p A) : ℝ≥0∞ :=
  ⨆ (b : ℝ) (_ : ∀ i < k, ‖(WittVector.digit (show Ainf p A from w) i)‖ ≤ Real.exp (-b)),
    ENNReal.ofReal b

lemma norm_ghost_le (i : ℤ) (w : DigitRing p A) : ‖ghost i w‖ ≤ 1 :=
  (Ainf.thetaIterate p A i w).2

end DigitRing
end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
