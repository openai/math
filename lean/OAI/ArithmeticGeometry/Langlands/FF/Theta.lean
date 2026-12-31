module

public import OAI.ArithmeticGeometry.Langlands.FF.Maps
public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.RingTheory.Langlands.LogDefs

/-!
# Annuli over a tilt: θ and t

* `Bt p A I` is shorthand for `B p (Tilt p A) I`.
* `theta p A : Bt p A .unit →ₐ[ℚ_[p]] A` is the untilt evaluation.
* For algebras over the completed algebraic closure we have a period `t p A I`.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands RingTheory.Langlands

open Filter Topology
open B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable {I J : Region}

variable (p A I) in
/-- The annulus ring over a tilt. -/
abbrev Bt := B p (Tilt p A) I

section Theta
variable [Perfectoid p A] (p A)

/-- Data of a θ map, determined on Teichmüller lifts. -/
structure Evaluation where
  map : Bt p A .unit →ₐ[ℚ_[p]] A
  norm_le (x) : ‖map x‖ ≤ ‖x‖
  teich (x) : map (teich p .unit x) = x.sharp
  surjective : Function.Surjective map

/-- θ data for the system of annulus rings. -/
class Theta [Theory] where
  eval (p : ℕ) [Fact p.Prime] (A : Type) [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
    [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
    [Perfectoid p A] : Evaluation p A

variable [Theta]

/-- Evaluation induced by untilting. -/
def theta : Bt p A .unit →ₐ[ℚ_[p]] A :=
  (Theta.eval p A).map

variable {p A}

lemma norm_theta_le (x : Bt p A .unit) : ‖theta p A x‖ ≤ ‖x‖ :=
  (Theta.eval p A).norm_le x

@[simp] lemma theta_teich (x : Tilt p A) : theta p A (teich p .unit x) = x.sharp :=
  (Theta.eval p A).teich x

lemma theta_surjective : Function.Surjective (theta p A) :=
  (Theta.eval p A).surjective

@[fun_prop]
lemma continuous_theta : Continuous (theta p A) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact norm_theta_le _).continuous

end Theta

variable [NormedAlgebra (Cp p) A]

section
variable (p A I)

/-- The chosen roots of unity as an element of the tilt. -/
def eps : Tilt p A := algebraMap _ _ (Tilt.eps p).val

/-- The period t. -/
def t : Bt p A I := pLog (teich p I (eps p A))

def mu : Bt p A I := teich p I (eps p A) - 1

def xi : Bt p A I :=
  ∑ i ∈ Finset.range p, teich p I (algebraMap _ _ (Tilt.epsRoot p).val) ^ i

end

section
variable [Theta] (p A)

/-- Basic laws of t for one algebra. -/
class TLawsAt : Prop where
  summable_t (I : Region) : Summable (pLogTerm (teich p I (eps p A)))
  res_t {I J : Region} (h : J ≤ I) :
    res p _ h (t p A I) = t p A J
  phi_t {I J : Region} (n : ℤ) (h : Region.Fits ((p : ℝ) ^ n) I J) :
    phi p _ n h (t p A I) = ((p : ℚ_[p]) ^ n) • t p A J
  t_regular (I : Region) : IsRegular (t p A I)
  theta_eq_zero_iff [Perfectoid p A] (x : Bt p A .unit) :
    theta p A x = 0 ↔ t p A .unit ∣ x
  sep {x : Bt p A .unit} :
    (∀ n : ℕ, t p A .unit ^ n ∣ x) → x = 0

end

/-- Global basic t-laws. -/
class TLaws [Theory] [Theta] : Prop where
  holds (p : ℕ) [Fact p.Prime] (A : Type) [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
    [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
    [NormedAlgebra (Cp p) A] : TLawsAt p A

attribute [instance] TLaws.holds

section
variable [Theta] [TLawsAt p A]

lemma summable_t (I : Region) : Summable (pLogTerm (teich p I (eps p A))) :=
  TLawsAt.summable_t _

lemma res_t (h : J ≤ I) : res p _ h (t p A I) = t p A J :=
  TLawsAt.res_t _

lemma phi_t (n : ℤ) (h : Region.Fits ((p : ℝ) ^ n) I J) :
    phi p _ n h (t p A I) = ((p : ℚ_[p]) ^ n) • t p A J :=
  TLawsAt.phi_t _ _

lemma t_regular (I : Region) : IsRegular (t p A I) :=
  TLawsAt.t_regular _

lemma theta_eq_zero_iff [Perfectoid p A] (x : Bt p A .unit) :
    theta p A x = 0 ↔ t p A .unit ∣ x :=
  TLawsAt.theta_eq_zero_iff _

lemma t_sep {x : Bt p A .unit} : (∀ n : ℕ, t p A .unit ^ n ∣ x) → x = 0 :=
  TLawsAt.sep

end

variable [Theta] [TLaws]

@[simp] lemma t_ne_zero : t p A I ≠ 0 :=
  (t_regular I).ne_zero

@[simp] lemma frob_t : frob p _ (t p A .allPlus) = p * t p A .allPlus := by
  rw [frob_apply, phi_t, zpow_one, Algebra.smul_def, map_natCast]

@[simp] lemma theta_t [Perfectoid p A] : theta p A (t p A .unit) = 0 :=
  (theta_eq_zero_iff _).mpr dvd_rfl

end OAI.ArithmeticGeometry.Langlands.FF
