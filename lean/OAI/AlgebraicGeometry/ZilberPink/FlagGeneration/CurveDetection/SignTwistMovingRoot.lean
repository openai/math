module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistCoordinateDerivatives

/-!
# Driving the moving root while preserving all divisors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

open scoped Classical in
def velocity (a : BedIx ι) : B.A :=
  if a = none then 1 else if a = some u then m.unit_U.unit⁻¹.val else 0

lemma velocity_w : m.velocity none = 1 := by simp [velocity]

lemma velocity_u : m.U * m.velocity (some u) = 1 := by
  simp only [velocity,reduceCtorEq,↓reduceIte]
  exact m.unit_U.mul_val_inv

lemma velocity_r (a) : fac B a * B.partialD a m.r = m.r * m.velocity a := by
  by_cases h : ScalingDir a
  · rcases h with rfl|rfl
    · rw [m.dr_w,m.velocity_w,mul_one,mul_comm]; rfl
    · rw [m.dr_u,r,mul_right_comm,m.velocity_u]; rfl
  · obtain ⟨h₁,h₂⟩ := not_or.mp h
    rw [m.dr_off h,velocity,ite_eq_right h₁,ite_eq_right h₂,mul_zero,mul_zero]

private lemma adjust {R : Type} [CommRing R] (d x y : R) (h : IsCoprime d y) :
    ∃ v, d ∣ x + y*v := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨-b*x,a*x,by linear_combination -x * e⟩

lemma option_drive (a) :
    ∃ y, m.n₁ ∣ y - C (m.velocity a) ∧
    m.H0 ∣ C (fac B a)*B.lineD (some a) m.H0 + (X*y)*derivative m.H0 := by
  obtain ⟨v,h⟩ := adjust m.H0
    (C (fac B a)*B.lineD (some a) m.H0 + (X*C (m.velocity a))*derivative m.H0)
    (m.pair * derivative m.H0) (m.pair_coprime.symm.mul_right m.H0_sep)
  refine ⟨C (m.velocity a) + m.n₁*v,⟨v,by ring⟩,?_⟩
  rw [pair] at h
  convert h using 1
  ring

def drive (a) := (m.option_drive a).choose
def k (a) := X * m.drive a

lemma drive_mod (a) : m.n₁ ∣ m.drive a - C (m.velocity a) :=
  (m.option_drive a).choose_spec.1

/-- Lifted derivation. -/
def steer (a : BedIx ι) : Derivation ℚ B.A[X] B.A[X] :=
  C (fac B a) • B.lineD (some a) + m.k a • B.lineD none

lemma steer_apply (a P) :
    m.steer a P = C (fac B a)*B.lineD (some a) P + m.k a * derivative P := rfl

lemma steer_H0 (a) : m.H0 ∣ m.steer a m.H0 :=
  (m.option_drive a).choose_spec.2

lemma drive_scale {a} (h : ScalingDir a) : m.H0 ∣ m.drive a := by
  have e := m.steer_H0 a
  rw [m.steer_apply,m.dH0 h,mul_zero,zero_add,k,mul_right_comm] at e
  apply IsCoprime.dvd_of_dvd_mul_left _ e
  exact (m.pair_coprime.symm.of_isCoprime_of_dvd_right (dvd_mul_right ..)).mul_right m.H0_sep

lemma steer_X (a) : X ∣ m.steer a X := by
  rw [m.steer_apply,Plain.lineD_some,polyD_X,mul_zero,derivative_X,mul_one,zero_add]
  exact dvd_mul_right ..

lemma steer_n (a) : m.n₁ ∣ m.steer a m.n₁ := by
  rw [m.steer_apply,m.dn,mul_neg,← map_mul,m.velocity_r,map_mul,k]
  have e : derivative m.n₁ = 1 := by simp [n₁]
  rw [e,mul_one,show m.drive a = C (m.velocity a) + (m.drive a - C (m.velocity a)) by ring,
    mul_add, ← add_assoc]
  apply dvd_add _ (dvd_mul_of_dvd_right (m.drive_mod a) _)
  rw [add_comm,← sub_eq_add_neg,← sub_mul]
  exact dvd_mul_right ..

section
variable {R : Type} [CommRing R] [Algebra ℚ R] {d : Derivation ℚ R R} {x y : R}

private lemma stays_mul (h : x ∣ d x) (k : y ∣ d y) : x*y ∣ d (x*y) := by
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y]
  exact dvd_add (mul_dvd_mul_left _ k) (mul_dvd_mul_right h _)

private lemma stays_left (h : IsCoprime x y) (k : x*y ∣ d (x*y)) : x ∣ d x := by
  rw [d.leibniz,smul_eq_mul,smul_eq_mul] at k
  apply h.dvd_of_dvd_mul_left
  exact (dvd_add_right (dvd_mul_right _ _)).mp ((dvd_mul_right ..).trans k)

end

lemma coprime_F_H : IsCoprime m.F m.H := m.H0_sep.isCoprime

lemma steer_F (a) : m.F ∣ m.steer a m.F :=
  stays_left m.coprime_F_H (m.steer_H0 a)

lemma steer_F0 (a) : m.F0 ∣ m.steer a m.F0 := by
  rw [m.F0_eq]
  exact stays_mul (m.steer_X _) (m.steer_F _)

lemma steer_A (a) : m.A ∣ m.steer a m.A :=
  stays_mul (m.steer_X _) (stays_mul (m.steer_n _) (stays_left m.coprime_F_H.symm
    (by rw [mul_comm]; exact m.steer_H0 _)))

lemma steer_g (a) : m.g ∣ m.steer a m.g :=
  stays_mul (m.steer_F _) (m.steer_A _)
