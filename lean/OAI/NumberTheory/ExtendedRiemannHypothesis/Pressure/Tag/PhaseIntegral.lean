module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Dwork
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Charge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Exp

/-!
# Integral phases

These are terminal cases of the reductions: valuation gain exactly
or more than compensating for the scaling.
-/

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open PowerSeries

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

lemma Admissible.image {D : LocalData R K p} {t P H}
    (ha : D.Admissible t P H) (l : L) (x : Signal R L X) :
    IntegralSeries P.v (D.image l x) := by
  intro d
  rw [image_apply, Signal.map_apply]
  simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact ha.integral _

variable [CharZero K] [hp : Fact p.Prime] (D : LocalData R K p) {x : Signal R L X}

/-- No gain needed. -/
lemma integral_phase_unscaled (hx : x.Vanishes) : D.Integral (D.phase 0 x) := by
  intro t P H ha l
  exact (ha.image l x).subst P.price.ultra (D.hasSubst_image hx l)
    (D.integral_exp_zero P.price.ultra ha.lt_one)

/-- An ordinary p-divisibility pays up to p units. -/
lemma integral_phase_divisible {n : ℕ} (hn : n ≤ p) (hx : x.Vanishes)
    (hd : (p : Signal R L X) ∣ x) : D.Integral (D.phase n x) := by
  intro t P H ha l
  have hi := D.integral_exp_zero P.price.ultra ha.lt_one
  rw [exp, pow_zero, mul_one] at hi
  have hs := (D.hasSubst_image hx l).smul' (D.s ^ n)
  rw [D.phase_eq_exp n hx, mul_smul, ← subst_rescale _ hs]
  refine IntegralSeries.subst P.price.ultra ?_ hs hi
  obtain ⟨y, rfl⟩ := hd
  rw [map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_comm]
  exact (ha.image l y).smul (D.av_p_mul_s_pow ha.lt_one hn)

/-- Dwork gain after signal substitution. -/
lemma integral_phase_frob (hx : x.Vanishes) :
    D.Integral (D.phase 1 x * D.phase p (-(x ^ p))) := by
  intro t P H ha l
  rw [Pi.mul_apply, D.phase_eq_exp 1 hx, D.phase_eq_exp p (hx.pow hp.out.ne_zero).neg,
    ← subst_exp_add ((D.hasSubst_image hx l).smul' _)
      ((D.hasSubst_image (hx.pow hp.out.ne_zero).neg l).smul' _),
    pow_one, map_neg, map_pow, smul_neg, ← sub_eq_add_neg]
  have h := D.hasSubst_image hx l
  have ha' := (ha.image l x).subst P.price.ultra h (D.dwork_integral P.price.ultra ha.lt_one)
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' _) h, subst_sub h,
    subst_smul h, subst_smul h, subst_pow h, subst_X h] at ha'
  · exact ha'
  · simp [PowerSeries.smul_eq_C_mul, hp.out.ne_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
