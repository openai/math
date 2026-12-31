module

public import OAI.ArithmeticGeometry.Langlands.FF.Theta
public import OAI.ArithmeticGeometry.Langlands.FF.B.Basic

/-!
# Annular divisors API

The divisor of t is given by the Frobenius orbit of the θ point. Also,
the cyclotomic and p-root choices of generator ξ both give this point.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open B

namespace Region

/-- The plus condition effectively includes all larger radii, so for
division we should run through at least cofinally many of these. -/
def Full (I : Region) : Prop := I.plus → ∀ s ∈ I, ∀ r : ℝ, s ≤ r → r ∈ I

variable {I : Region} {a b : ℝ} {ha : 0 < a} {hab : a ≤ b}

lemma full (h : ¬ I.plus) : I.Full := fun hi => (h hi).elim

lemma full_Icc : (Icc a b ha hab).Full := full not_false
lemma full_unit : unit.Full := full_Icc
lemma full_all : all.Full := full not_false
lemma full_allPlus : allPlus.Full := fun _ _ hs _ => lt_of_lt_of_le hs
lemma full_plusTail : (plusTail a ha).Full := fun _ _ hs _ => le_trans hs

end Region

section
variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable [NormedAlgebra (Cp p) A]
variable (p A)

/-- The chosen roots of p in the tilt. -/
def pFlat : Tilt p A := algebraMap _ _ (Tilt.pFlat p).val

/-- Alternative generator `[p♭] − p`. -/
def xiP (I : Region) : Bt p A I := teich p I (pFlat p A) - p

end

local macro "∀A " p:ident A:ident ", " P:term : term =>
  `(∀ {$p : ℕ} [Fact (Nat.Prime $p)]
    {$A : Type} [NormedCommRing $A] [NormedAlgebra ℚ_[$p] $A]
      [IsUltrametricDist $A] [NormOneClass $A] [NormPowClass $A] [CompleteSpace $A]
    [NormedAlgebra (Cp $p) $A], $P)

class Divisors [Theory] [Theta] : Prop where
  t_pow_dvd : ∀A p A, ∀ [Perfectoid p A] {I : Region}, I.Full →
    ∀ (x : Bt p A I) (n : ℕ),
    t p A I ^ n ∣ x ↔ ∀ (i : ℤ) (h : (p : ℝ)^i ∈ I),
      t p A .unit ^ n ∣ phi p _ i (Region.fits_unit h) x
  isUnit_t : ∀A p A, ∀ {I : Region}, I.Full →
    (∀ i : ℤ, (p : ℝ)^i ∉ I) → IsUnit (t p A I)
  gauss_mul_t : ∀A p A, ∀ {I : Region} {s : ℝ}, s ∈ I → ∀ x,
    gauss s (x * t p A I) = gauss s x * gauss s (t p A I)
  xiP_dvd_iff : ∀A p A, ∀ [Perfectoid p A] {I : Region} (h : (1 : ℝ) ∈ I) (x : Bt p A I),
    xiP p A I ∣ x ↔ theta p A (res p _ (Region.unit_le h) x) = 0
  isUnit_xiP : ∀A p A, ∀ {I : Region}, I.Full →
    (1 : ℝ) ∉ I → IsUnit (xiP p A I)
  associated_xi_xiP : ∀A p A, ∀ I, Associated (xi p A I) (xiP p A I)
  associated_xiP_t : ∀A p A, ∀ {I : Region}, I.Full →
    (∀ i : ℤ, (p : ℝ)^i ∈ I → i = 0) →
    Associated (xiP p A I) (t p A I)
  gauss_xiP : ∀A p A, ∀ {I : Region} {s : ℝ}, s ∈ I →
    gauss s (xiP p A I) = max ((p : ℝ)⁻¹ ^ s) (p : ℝ)⁻¹
  associated_mu_t : ∀A p A, ∀ {I : Region},
    (∀ s ∈ I, (p : ℝ)⁻¹ < s) → Associated (mu p A I) (t p A I)
  mu_sq_dvd : ∀A p A, ∀ I, mu p A I ^ 2 ∣ t p A I - mu p A I

export Divisors (t_pow_dvd isUnit_t gauss_mul_t xiP_dvd_iff isUnit_xiP associated_xi_xiP
  associated_xiP_t gauss_xiP associated_mu_t mu_sq_dvd)

lemma one_lt_p (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma only_zero_node (p : ℕ) [Fact p.Prime] {I : Region}
    (h : ∀ s ∈ I, (p : ℝ)⁻¹ < s ∧ s < p) (i : ℤ) (hi : (p : ℝ)^i ∈ I) : i = 0 := by
  obtain ⟨hl, hr⟩ := h _ hi
  have hl' : (p : ℝ)^(-1 : ℤ) < (p : ℝ)^i := by simpa
  have hr' : (p : ℝ)^i < (p : ℝ)^(1 : ℤ) := by simpa
  rw [zpow_lt_zpow_iff_right₀ (one_lt_p p)] at hl' hr'
  omega

namespace B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I J : Region}

lemma phi_zero_apply (h : Region.Fits ((p : ℝ)^(0 : ℤ)) I J) (hj : J ≤ I)
    (x : B p R I) :
    phi p R 0 h x = res p R hj x := by
  rw [← phi_zero (h := by rw [zpow_zero, Region.fits_one]) (res p R hj x), phi_res]

end B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable [NormedAlgebra (Cp p) A]
variable [Theta] [Divisors]
variable {I : Region}

lemma associated_xiP_t_unit : Associated (xiP p A .unit) (t p A .unit) := by
  refine associated_xiP_t Region.full_unit (only_zero_node p fun s hs => ?_)
  rw [Region.mem_unit.mp hs]
  exact ⟨inv_lt_one_of_one_lt₀ (one_lt_p p), one_lt_p p⟩

lemma t_pow_dvd_one [Perfectoid p A] (h : (1 : ℝ) ∈ I) (full : I.Full)
    (only : ∀ i : ℤ, (p : ℝ)^i ∈ I → i = 0) (x : Bt p A I) (n : ℕ) :
    t p A I ^ n ∣ x ↔ t p A .unit ^ n ∣ res p _ (Region.unit_le h) x := by
  rw [t_pow_dvd full]
  refine ⟨fun H => ?_, fun H i hi => ?_⟩
  · have h0 : (p : ℝ) ^ (0 : ℤ) ∈ I := by rwa [zpow_zero]
    rw [← phi_zero_apply (Region.fits_unit h0)]
    exact H 0 h0
  obtain rfl := only i hi
  rwa [phi_zero_apply _ (Region.unit_le h)]

end OAI.ArithmeticGeometry.Langlands.FF
