module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
open intervalIntegral
open scoped Real

structure Day (f : ℂ → ℂ) : Prop where
  periodic : Function.Periodic f (π:ℂ)
  mirror : ∀ z, f ((π:ℂ)-z) = f z
  diff : ∀ {t : ℂ}, |t.im| ≤ 1/8 → DifferentiableAt ℂ f t
  bound : ∀ {t : ℂ}, |t.im| ≤ 1/8 → ‖f t‖ ≤ 100

namespace Day
variable {f : ℂ → ℂ} (h : Day f)

def wave (k : ℤ) (z : ℂ) := Complex.exp ((-2 * k) * Complex.I * z)

theorem wave_translate (k : ℤ) (z : ℂ) {t : ℝ} (m : ℤ) (eq : k * t = m * π) :
    wave k (z+t) = wave k z := by
  have e := congrArg Complex.ofReal eq
  push_cast at e
  rw [wave, mul_add, Complex.exp_add, show _ * (t : ℂ) = ((-m:ℤ):ℂ) * (2 * π * Complex.I) by
    push_cast; linear_combination -2 * Complex.I * e, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rfl

/-- Unnormalized Fourier coefficient. -/
def coeff (f : ℂ → ℂ) (k : ℤ) := ∫ t in (0:ℝ)..π, wave k t * f t

include h

theorem cont : Continuous (fun t : ℝ => f t) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h.diff (by norm_num)).continuousAt.comp Complex.continuous_ofReal.continuousAt

theorem estimate (k : ℤ) : ‖coeff f k‖ ≤ Real.exp (-|(k:ℝ)|/4) * 100 * π := by
  let y : ℝ := if (k:ℝ) < 0 then 1/8 else -(1/8)
  have hy : |y| ≤ 1/8 := by unfold y; split <;> norm_num
  let g z := wave k z * f z
  have gp (z) : g (π+z) = g z := by
    unfold g; rw [add_comm, h.periodic, wave_translate k z k rfl]
  have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0 ⟨π,y⟩ (by
    intro z hz
    have hzy : z.im ∈ Set.uIcc 0 y := hz.2
    have b : |z.im| ≤ 1/8 := abs_le.mpr
      (Set.uIcc_subset_Icc (by norm_num) (abs_le.mp hy) hzy)
    exact (DifferentiableAt.mul (by unfold wave; fun_prop) (h.diff b)).differentiableWithinAt)
  simp [gp, sub_eq_zero] at e
  change ‖∫ t in (0:ℝ)..π, g t‖ ≤ _
  rw [e]
  refine (norm_integral_le_of_norm_le_const
    (C := Real.exp (-|(k:ℝ)|/4) * 100) ?_).trans (by rw [sub_zero, abs_of_pos Real.pi_pos])
  intro t _
  unfold g
  rw [norm_mul]
  refine mul_le_mul ?_ (h.bound (by simpa using hy)) (norm_nonneg _) (Real.exp_pos _).le
  rw [wave, Complex.norm_exp, Real.exp_le_exp]
  simp [Complex.mul_re, Complex.mul_im]
  unfold y; split
  · rw [abs_of_neg ‹_›]; linarith
  · rw [abs_of_nonneg (not_lt.mp ‹_›)]; linarith

variable {N : ℕ}

theorem hasSum (hN : 0 < N)
    (sm : Summable (fun k : ℤ => coeff f (k*N))) :
    HasSum (fun k : ℤ => coeff f (k*N))
      ((π/N:ℝ) * ∑ j ∈ Finset.range N, f (j*(π/N):ℝ)) := by
  let T : ℝ := π/N
  have hp : 0 < T := by unfold T; positivity
  have : Fact (0 < T) := ⟨hp⟩
  have tn : N * T = π := by unfold T; field_simp
  let a (j : ℕ) : ℝ := j * T
  have asucc j : a (j+1) = T + a j := by unfold a; push_cast; ring
  let F (x : ℝ) := (T:ℂ) * ∑ j ∈ Finset.range N, f (x+a j:ℝ)
  have per : Function.Periodic F T := by
    intro x
    unfold F
    simp_rw [add_assoc x T, ← asucc]
    congr 1
    have e : f (x+a N:ℝ) = f (x+a 0:ℝ) := by simp [a, tn, h.periodic _]
    apply add_right_cancel (b := f (x+a 0:ℝ))
    rw [← Finset.sum_range_succ' (fun j => f (x+a j:ℝ)), Finset.sum_range_succ, e]
  let g : C(AddCircle T, ℂ) := ⟨per.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    (show Continuous F from continuous_const.mul (continuous_finsetSum _ fun j _ =>
      h.cont.comp (continuous_id.add continuous_const)))⟩
  have eq : fourierCoeff g = fun k => coeff f (k*N) := by
    have tt : (T:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    funext k
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    let w (x : ℝ) := wave (k*N) x * f x
    have e (x : ℝ) : fourier (-k) (x:AddCircle T) • g x =
        (T:ℂ) * ∑ j ∈ Finset.range N, w (x+a j) := by
      rw [smul_eq_mul, show g x = F x from rfl, fourier_coe_apply,
        show 2 * (π:ℂ) * _ * _ * _ / T = -2 * ((k*N:ℤ):ℂ) * Complex.I * x by
          rw [← tn]; push_cast; field_simp]
      unfold F
      rw [mul_left_comm, Finset.mul_sum (a := Complex.exp _)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold w
      rw [Complex.ofReal_add, wave_translate _ _ (k*j) (by
        rw [← tn]; unfold a; push_cast; ring)]
      rfl
    have wc : Continuous w := Continuous.mul (by unfold wave; fun_prop) h.cont
    simp_rw [e]
    rw [integral_const_mul, integral_finsetSum (f := fun j x => w (x+a j)) (fun j _ =>
      (wc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
    simp_rw [integral_comp_add_right, zero_add, ← asucc]
    rw [sum_integral_adjacent_intervals (fun _ _ => wc.intervalIntegrable ..)]
    simp [a, tn, coeff, w, hp.ne']
  rw [← eq] at sm ⊢
  have s := has_pointwise_sum_fourier_series_of_summable sm 0
  rw [show g 0 = F 0 from rfl] at s
  simpa [F, a, T, fourier_eval_zero] using s

theorem err (hN : 0 < N) :
    ‖(π/N:ℝ) * ∑ j ∈ Finset.range N, f (j*(π/N):ℝ) - coeff f 0‖ ≤
      200 * π / (Real.exp (N/4) - 1) := by
  let p := Real.exp (N/4)
  have p1 : 1 < p := Real.one_lt_exp_iff.mpr (by positivity)
  have pp : 0 < p := by linarith
  let b (k : ℤ) := p⁻¹ ^ k.natAbs * 100 * π
  let y := (1-p⁻¹)⁻¹ * 100 * π
  have s : HasSum b (y+y-b 0) := by
    have hs := ((hasSum_geometric_of_lt_one (inv_nonneg.mpr pp.le)
      (inv_lt_one_of_one_lt₀ p1)).mul_right 100).mul_right π
    apply HasSum.of_nat_of_neg <;> simpa [b] using hs
  have hb (k : ℤ) : ‖coeff f (k*N)‖ ≤ b k := by
    simpa only [b, p, ← Real.exp_neg, ← Real.exp_nat_mul, Int.cast_mul, Int.cast_natCast,
      abs_mul, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs, mul_neg, ← mul_div_assoc, neg_div] using
      h.estimate (k*N)
  have ht := h.hasSum hN (s.summable.of_norm_bounded hb)
  refine ((ht.sub (hasSum_ite_eq 0 (coeff f 0))).norm_le_of_bounded
    (s.sub (hasSum_ite_eq 0 (b 0))) ?_).trans ?_
  · intro k
    by_cases hk : k = 0
    · simp [hk]
    simpa [hk] using hb k
  · change _ ≤ 200 * π / (p-1)
    simp only [y, b, Int.natAbs_zero, pow_zero, one_mul]
    have : 0 < p-1 := by linarith
    apply le_of_eq
    field_simp; ring

theorem zero : coeff f 0 = 2 * ∫ t in (0:ℝ)..π/2, f t := by
  simp [coeff, wave]
  rw [← integral_add_adjacent_intervals (b := π/2)
    (h.cont.intervalIntegrable ..) (h.cont.intervalIntegrable ..), two_mul]
  have e := integral_comp_sub_left (a := 0) (b := π/2) (fun t => f t) π
  simp only [Complex.ofReal_sub, h.mirror, sub_zero, show π - π/2 = π/2 by ring] at e
  rw [e]

theorem approx (hN : 0 < N) :
    |4 * (∫ t in (0:ℝ)..π/2, f t).re -
      2 * (π/N) * (∑ j ∈ Finset.range N, f (j*(π/N):ℝ)).re| ≤
      400 * π / (Real.exp (N/4) - 1) := by
  have a := (Complex.abs_re_le_norm _).trans (h.err hN)
  rw [h.zero, Complex.sub_re, Complex.re_ofReal_mul, two_mul, Complex.add_re] at a
  rw [abs_le] at a ⊢
  constructor
  · linear_combination 2 * a.2
  · linear_combination 2 * a.1

end Day
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
