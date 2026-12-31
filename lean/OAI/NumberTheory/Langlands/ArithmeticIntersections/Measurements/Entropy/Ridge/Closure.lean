module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Bound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Integrated
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage.Settle

/-!
# The ridge averaging bound
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Real (log)
open Filter
open scoped Topology

private theorem overhead_eventually (c : ℝ) (hc : 0 < c) :
    ∀ᶠ J : ℕ in atTop, c*(1 + log J) ≤ J := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*c*log (2*c)))]
    with J hj size
  have := Real.log_le_sub_one_of_pos (by positivity : 0 < (J:ℝ)/(2*c))
  rw [Real.log_div (by positivity) (by positivity), le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at this
  linear_combination this / 2 + size / 2

private theorem conditions {s d I ℓ : ℝ} (hs : 0 < s) (hd : 0 < d) (hI : 0 < I)
    (hl : 0 < ℓ) (ht : ℓ < log 2) :
    ∀ᶠ J : ℕ in atTop,
      ℓ + log 2 / J ≤ log 2 ∧ log 2 / J ≤ ℓ/100 ∧
      (200*I + 2*s)*(log 2 / J) ≤ 1 ∧
      I * (10*s*d*(1 + log J)) ≤ J ∧
      s*d*I ≤ 2^J := by
  have h : Tendsto (fun J : ℕ => log 2 / J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

  filter_upwards [
    (h.const_add ℓ).eventually_le_const (by simpa using ht),
    h.eventually_le_const (by positivity : (0:ℝ) < ℓ/100),
    (h.const_mul (200*I + 2*s)).eventually_le_const (by simp : _ < (1:ℝ)),
    overhead_eventually (I*(10*s*d)) (by positivity),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (s*d*I))]
    with J h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, by rwa [← mul_assoc], h₅⟩

public theorem bound : Bound := by
  intro d C hd hC
  refine ⟨10^7*A d C, one_le_mul_of_one_le_of_one_le (by norm_num) (A_one hd hC), ?_⟩
  intro R I a b ℓ hR hI ha hab len ht
  let s := max 100 (2*a*R*I)
  have hs : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have i0 : 0 < I := zero_lt_one.trans_le hI
  have hl : 0 < ℓ := by rw [len]; exact Real.log_pos ((one_lt_div ha).mpr hab)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_integrated s hs hI).and
    (conditions hs (zero_lt_one.trans_le hd) i0 hl ht))
  refine ⟨T, ?_⟩
  intro J q N hJ hq hN tj tq smallJ size dvd M hM S
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := (hT J tj).2

  let p : Stage :=
    { d, C, a, b, ℓ, M, R, I, s, J, q, N, S, hd, hC, ha, hab, len, hM, hR, hI, hJ, hq, hN, dvd
      H := A d C
      hH := A_one hd hC
      sh := le_max_left ..
      sRI := le_max_right ..
      Wle := size
      δ := log 2 / J
      step := div_mul_cancel₀ _ (by positivity)
      short := h₁
      small := h₂
      precision := h₃
      overhead := le_of_mul_le_mul_left (h₄.trans smallJ) i0
      tail := h₅
      ints := by
        intro r rd rc gap z hz
        have := (hT q tq).1 hN size r gap hz
        rwa [rd, rc] at this }
  exact p.settle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
