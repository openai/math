module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear

/-!
A commutator as normalization axis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6.Patch
open Nat (Primes)

def axis (h : Γ) : Γ := qbarConj * h * qbarConj⁻¹ * h⁻¹

lemma axis_inv (h : Γ) : axis h * qbarConj = qbarConj * (axis h)⁻¹ := by
  simp [axis, mul_assoc]

variable (E : EC ℚ) (p : Primes)

def axle (h : Γ) : ℤ_[p] :=
  (E.cof.act p (axis h) - 1).det

variable {R : Type*} [CommRing R]

lemma axis_char (χ : Γ →* R) (h : Γ) : χ (axis h) = 1 := by
  rw [axis, map_mul, map_mul, map_mul, mul_right_comm (χ _), ← map_mul, mul_inv_cancel,
    map_one, one_mul, ← map_mul, mul_inv_cancel, map_one]

variable [Algebra ℤ_[p] R] (χ : Γ →* R)

lemma gear_axis (h : Γ) :
    E.gear p χ (axis h) = (E.cof.act p (axis h)).map (algebraMap ℤ_[p] R) := by
  rw [gear_apply, axis_char, one_smul]

lemma axle_det (h : Γ) :
    (E.gear p χ (axis h) - 1).det = algebraMap ℤ_[p] R (E.axle p h) := by
  rw [axle, RingHom.map_det, gear_axis, map_sub, map_one]
  rfl

lemma prod_shaft {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι A) (h : IsRegular M.det) : Function.Injective M.mulVec := by
  intro x y e
  have g := congrArg M.adjugate.mulVec e
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec] at g
  exact funext fun i => h.1 (congrFun g i)

/-- Normalization at axis, clearing denominators by axle determinant. -/
def fasten (h : Γ) (z : Γ → E.cofShape → R) : Γ → E.cofShape → R :=
  (algebraMap ℤ_[p] R (E.axle p h)) • z -
    post (E.gear p χ) ((E.gear p χ (axis h) - 1).adjugate.mulVec (z (axis h)))

lemma fasten_coin (h : Γ) (z : Γ → E.cofShape → R) :
    Coin (E.gear p χ) (E.fasten p χ h z)
      ((algebraMap ℤ_[p] R (E.axle p h)) • z) := by
  rw [fasten, sub_eq_add_neg, ← post_neg_ring]
  exact ⟨_, rfl⟩

lemma fasten_axis (h : Γ) (z : Γ → E.cofShape → R) :
    E.fasten p χ h z (axis h) = 0 := by
  rw [fasten, Pi.sub_apply, Pi.smul_apply, post_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, axle_det, sub_self]

lemma fasten_law (h : Γ) {z : Γ → E.cofShape → R} (hz : Law (E.gear p χ) z) :
    Law (E.gear p χ) (E.fasten p χ h z) :=
  (E.fasten_coin p χ h z).symm.law (hz.smul _)

lemma continuous_fasten [TopologicalSpace R] [IsTopologicalRing R] (h : Γ)
    (hc : Continuous (E.gear p χ)) {z : Γ → E.cofShape → R} (hz : Continuous z) :
    Continuous (E.fasten p χ h z) :=
  (E.fasten_coin p χ h z).symm.continuous hc (hz.const_smul _)

variable {h : Γ} {z : Γ → E.cofShape → R}

lemma axis_injective (hd : IsRegular (algebraMap ℤ_[p] R (E.axle p h))) :
    Function.Injective (E.gear p χ (axis h) - 1).mulVec :=
  prod_shaft _ (by rwa [axle_det])

lemma axis_arch (hd : IsRegular (algebraMap ℤ_[p] R (E.axle p h)))
    (hz : Law (E.gear p χ) z) (ha : z (axis h) = 0) :
    z qbarConj = 0 := by
  apply E.axis_injective p χ hd
  rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hz' := hz.mul_inv ((axis h)⁻¹)
  rw [inv_inv, ha, act_zero, add_zero] at hz'
  have hc := congrArg z (axis_inv h)
  rw [hz, ha, zero_add, hz, hz', act_zero, add_zero] at hc
  exact hc

lemma axis_coin (hd : IsRegular (algebraMap ℤ_[p] R (E.axle p h)))
    {w : Γ → E.cofShape → R} (hc : Coin (E.gear p χ) z w) (ha : z (axis h) = w (axis h)) :
    z = w := by
  obtain ⟨x, rfl⟩ := hc
  have hx : x = 0 := by
    apply E.axis_injective p χ hd
    rw [Pi.add_apply, post_mulVec] at ha
    rw [Matrix.mulVec_zero]
    exact (add_eq_left.mp ha)
  rw [hx, post_zero_ring, add_zero]

lemma axis_zero (hd : IsRegular (algebraMap ℤ_[p] R (E.axle p h)))
    (hc : Coin (E.gear p χ) z 0) (ha : z (axis h) = 0) :
    z = 0 := E.axis_coin p χ hd hc ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
