module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Exponential beats polynomial
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

theorem Growth.tendsto_mul_exp_neg (P : Growth) :
    Tendsto (fun x => P x * Real.exp (-x)) atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := P.power
  have hu := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2^n : ℝ)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => mul_nonneg (P.nonneg _) (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hx' : 0 ≤ x := by linarith
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((hn _ hx').trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)) (Real.exp_pos _).le

variable {I : Type*} {v f : I → ℝ} {l : Filter I} {c : ℝ}

theorem Poly.tendsto_mul_exp_neg (h : Poly v f) (hv : Tendsto v l atTop) :
    Tendsto (fun i => f i * Real.exp (-v i)) l (𝓝 0) := by
  obtain ⟨P, hP⟩ := h
  refine squeeze_zero_norm' ?_ (P.tendsto_mul_exp_neg.comp hv)
  filter_upwards [hv.eventually (eventually_ge_atTop 0)] with i hi
  have hp := hP i
  rw [abs_of_nonneg hi] at hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

theorem Poly.tendsto_mul_exp (h : Poly v f) (hv : Tendsto v l atTop) (hc : 0 < c) :
    Tendsto (fun i => f i * Real.exp (-c * v i)) l (𝓝 0) := by
  have hu : Poly (fun i => c * v i) v :=
    ((Poly.const _ c⁻¹).mul (Poly.refl _)).congr (fun _ => inv_mul_cancel_left₀ hc.ne' _)
  simpa only [neg_mul] using (hu.trans h).tendsto_mul_exp_neg (hv.const_mul_atTop hc)

theorem Poly.eventually_le_exp_mul (h : Poly v f) (hv : Tendsto v l atTop) (hc : 0 < c) :
    ∀ᶠ i in l, |f i| ≤ Real.exp (c * v i) := by
  filter_upwards [(h.abs.tendsto_mul_exp hv hc).eventually
    (eventually_lt_nhds zero_lt_one)] with i hi
  rw [neg_mul, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul] at hi
  exact hi.le

theorem Growth.tendsto_mul_exp (P : Growth) (hc : 0 < c) :
    Tendsto (fun x => P x * Real.exp (-c * x)) atTop (𝓝 0) :=
  ((Poly.refl _root_.id).growth P).tendsto_mul_exp tendsto_id hc

theorem Growth.eventually_le_exp_mul (P : Growth) (hc : 0 < c) :
    ∀ᶠ x in atTop, P x ≤ Real.exp (c * x) :=
  (((Poly.refl _root_.id).growth P).eventually_le_exp_mul tendsto_id hc).mono
    (fun _ h => (le_abs_self _).trans h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
