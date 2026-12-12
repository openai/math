module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Contour

/-!
# Smoothing and truncation

Integrate the pure Gaussian estimate over an interval, using a
single finite prime cutoff throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

private lemma integrate {w : Nat.Primes → ℝ} {r : ℂ → ℂ}
    {S : Finset ℂ} {s : Finset Nat.Primes} {v t E b : ℝ}
    (hb : 0 ≤ b)
    (h : ∀ y ∈ Icc 0 b,
      ∑ z ∈ S, (r z * kernel v (t + y) z).re ≤
        (∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) + E) :
    ∑ z ∈ S, (r z * intervalFactor b z * kernel v t z).re ≤
      (∑ p ∈ s, w p * weight b v (Real.log p.val - t)) + b * E := by
  have hi (z : ℂ) : IntervalIntegrable (fun y => (r z * kernel v (t + y) z).re)
      volume 0 b := Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _
  have hd (p : Nat.Primes) : IntervalIntegrable
      (fun y => w p * density v (Real.log p.val - (t + y))) volume 0 b :=
    Continuous.intervalIntegrable
      (continuous_const.mul ((continuous_density v).comp' (by fun_prop))) _ _
  have his : IntervalIntegrable (fun y => ∑ z ∈ S, (r z * kernel v (t + y) z).re)
      volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun z _ => hi z)
  have hds : IntervalIntegrable
      (fun y => ∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun p _ => hd p)
  have hx := intervalIntegral.integral_mono_on hb his (hds.add intervalIntegrable_const) h
  rw [intervalIntegral.integral_finsetSum (fun z _ => hi z),
    intervalIntegral.integral_add hds intervalIntegrable_const,
    intervalIntegral.integral_finsetSum (fun p _ => hd p)] at hx
  simp_rw [integral_residue_kernel] at hx
  simpa only [intervalIntegral.integral_const_mul, ← sub_sub, weight,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hx

private lemma finite_cutoff (t R : ℝ) :
    ∃ s : Finset Nat.Primes, ∀ p, p ∈ s ↔ |Real.log p.val - t| ≤ R := by
  have hfin : {p : Nat.Primes | |Real.log p.val - t| ≤ R}.Finite := by
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine (finite_Iic ⌈Real.exp (R + t)⌉₊).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have h : Real.log p.val ≤ R + t := sub_le_iff_le_add.mp (abs_le.mp hp).2
    exact mem_Iic.mpr (by exact_mod_cast (Real.le_exp_of_log_le h).trans (Nat.le_ceil _))
  exact ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩

private lemma absorb {δ : ℝ} (hδ : 0 < δ) (b C : ℝ) :
    ∀ᶠ T : ℝ in atTop, b * (C * err δ T) ≤ Real.exp ((-1 / 2 + 5 * δ) * T) := by
  have ht : Tendsto (fun T => Real.exp (2 * δ * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop (b * C))] with T hT
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hT (err_nonneg _ _)).trans ?_
  rw [err, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

lemma GoodBox.smoothed {F r : ℂ → ℂ} {w : Nat.Primes → ℝ}
    {S : Finset ℂ} {δ c a H : ℝ}
    (B : GoodBox F r S δ c a H)
    (h : AtTwo F w)
    (hδ : 0 < δ) (hδ' : δ < 1 / 1000)
    (hc : 0 < c) (hc' : c ≤ δ ^ 2 / 10 ^ 12)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
      ∑ z ∈ S, (r z * intervalFactor b z * kernel (c * T) (T - u) z).re -
        Real.exp ((-1 / 2 + 5 * δ) * T) ≤
      ∑' p : Nat.Primes, w p * (if |Real.log p.val - T + u| ≤ R then
        weight b (c * T) (Real.log p.val - T + u) else 0) := by
  obtain ⟨C, hC⟩ := B.lower h
  filter_upwards [absorb hδ b C,
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (20000 * b))]
    with T hE hvar hbuf u R hu hR
  obtain ⟨s, hs⟩ := finite_cutoff (T - u) R
  simp only [id_eq] at hvar hbuf
  simp_rw [show ∀ x : ℝ, x - T + u = x - (T - u) by intro; ring]
  rw [tsum_eq_sum (s := s)]
  · simp_rw [← hs]
    apply sub_le_iff_le_add.mpr
    refine (integrate (s := s) (w := w) hb.le ?_).trans (add_le_add ?_ hE)
    · intro y hy
      have hw : Window δ c T (T - u + y) := by
        refine ⟨hδ, hδ', hc, hc', hvar, abs_le.mpr ?_⟩
        constructor <;> linarith [hy.1, hy.2, (abs_le.mp hu).1, (abs_le.mp hu).2]
      apply hC T _ hw
      intro p hp
      have hf : R < |Real.log p.val - (T - u)| := not_le.mp (mt (hs p).mpr hp)
      have ht := abs_sub_le (Real.log p.val) (T - u + y) (T - u)
      rw [add_sub_cancel_left, abs_of_nonneg hy.1] at ht
      linarith [hy.2]
    · exact Finset.sum_le_sum fun p hp => by rw [ite_eq_left hp]
  · intro p hp
    rw [ite_eq_right (mt (hs p).mpr hp), mul_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
