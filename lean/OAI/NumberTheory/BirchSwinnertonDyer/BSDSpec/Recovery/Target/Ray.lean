module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Right half-plane estimates for recovery

Absolute bounds use a fixed Euler majorant, uniform in dimension.
The volume estimate needs no uniformity here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target

open Sonar BSD.Sonar

variable (T : Target)

private abbrev Idx := Nat.Primes × ℕ

private theorem primeBand : Band (fun p : Nat.Primes => p.val) := by
  obtain ⟨e,he⟩ := rational_primes
  have h : Abelian.q ∘ e = (↑) := funext he
  exact h ▸ (band ℚ).reindex e

private theorem tail_est (a : Idx → ℂ) (z : ℂ) (hz : 1 ≤ z.re)
    (h : Summable fun i => ‖a i‖ * Real.exp (-(1:ℝ) * time (↑) i))
    (L : ℂ) (hs : HasSum (fun i => a i * Complex.exp (-z * time (↑) i)) L)
    (x : ℝ) (hx : 0 < x) (s : Finset Idx)
    (ho : ∀ i ∉ s, x ≤ (size (↑) i : ℝ)) :
    ‖L - ∑ i ∈ s, a i * Complex.exp (-z * time (↑) i)‖ ≤
      (∑' i, ‖a i‖ * Real.exp (-(1:ℝ) * time (↑) i)) * x ^ (1-z.re) := by
  have he := (hs.sub_const (∑ i ∈ s, a i * Complex.exp (-z * time (↑) i))).norm
  refine le_of_tendsto he ?_
  filter_upwards [Filter.eventually_ge_atTop s] with t ht
  rw [← Finset.sum_sdiff_eq_sub ht]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ t \ s, (‖a i‖ * Real.exp (-(1:ℝ) * time (↑) i)) * x ^ (1-z.re) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.neg_re, mul_zero, sub_zero, mul_assoc, Real.rpow_def_of_pos hx,
        ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have : Real.log x ≤ time (↑) i := Real.log_le_log hx (ho i (Finset.mem_sdiff.mp hi).2)
      nlinarith
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact h.sum_le_tsum _ (fun _ _ => by positivity)

private theorem log_bound (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * x ^ (1/4:ℝ) := by
  rw [Real.rpow_def_of_pos hx]
  have e := Real.add_one_le_exp (Real.log x * (1/4) - 1)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at e
  by_cases h : 0 ≤ Real.log x
  · nlinarith [Real.add_one_le_exp 1]
  linarith [Real.exp_pos (Real.log x * (1/4))]

private theorem atom_bd (i : Idx) :
    ‖atom (↑) T.pitch i‖ * Real.exp (-(1:ℝ) * time (↑) i) ≤
      T.g * 4 * (size (↑) i : ℝ)^(-5/4:ℝ) := by
  have hp : 1 ≤ (i.1.val:ℝ) := by exact_mod_cast i.1.property.pos
  have hp' : 0 < (i.1.val:ℝ) := by linarith
  let x := (size (↑) i : ℝ)
  have hx : (i.1.val:ℝ) ≤ x := by
    unfold x
    exact_mod_cast (show i.1.val ≤ size (↑) i from Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have hx' := hp'.trans_le hx
  rw [atom, pitch, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hp), Complex.norm_intCast, Complex.norm_natCast,
    neg_one_mul, Real.exp_neg, primeBand.exp_time]
  calc
    _ ≤ (2 * x ^ (1/4:ℝ)) * (2 * T.g * Real.sqrt x) / x * x⁻¹ := by
      gcongr
      · exact (Real.log_le_log hp' hx).trans (log_bound x hx')
      · unfold x
        rw [sqrt_size]
        exact T.trace_bound _ _
    _ = T.g * 4 * x^(-5/4:ℝ) := by
      rw [show (-5/4:ℝ) = 1/4 + 1/2 - 1 - 1 by norm_num,
        Real.rpow_sub hx', Real.rpow_sub hx', Real.rpow_add hx', Real.rpow_one,
        Real.sqrt_eq_rpow]
      ring

private theorem baseline :
    (∑' n : ℕ, ((n+1+1 : ℕ):ℝ)^(-5/4:ℝ)) ≤ 4 := by
  have he : (-5/4:ℝ) < -1 := by norm_num
  have h : AntitoneOn (fun x : ℝ => x^(-5/4:ℝ)) (Set.Ici ((1:ℕ):ℝ)) := by
    intro x hx y hy h
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx) h (by linarith)
  refine (h.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt he (by norm_num)) (fun x hx =>
      Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)).trans ?_
  rw [integral_Ioi_rpow_of_lt he (by norm_num)]
  norm_num

/-- Uniform tail estimate, arbitrary finite cut. -/
theorem universal_tail (z : ℂ) (hz : 1 ≤ z.re) (x : ℝ) (hx : 0 < x)
    (s : Finset (Nat.Primes × ℕ)) (hs : ∀ i ∉ s, x ≤ (size (↑) i : ℝ)) :
    ‖T.Q z - ∑ i ∈ s, atom (↑) T.pitch i * Complex.exp (-z * time (↑) i)‖ ≤
      (T.g:ℝ) * 18 * x ^ (1-z.re) := by
  have h := T.radio.toCarrier.summable_atom (σ:=1) (by norm_num)
  refine (tail_est _ z hz h _ (T.hasSum_Q _ (by linarith)) x hx s hs).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let e (i : Idx) := size (↑) i - 2
  have eq (i) : e i + 1 + 1 = size (↑) i := Nat.sub_add_cancel (primeBand.size_ge i)
  have he : Function.Injective e := by
    intro i j hij
    have : size (↑) i = size (↑) j := by rw [← eq, ← eq j, hij]
    obtain ⟨hi,hj⟩ := i.1.property.pow_inj j.1.property this
    exact Prod.ext (Subtype.ext hi) hj
  have hu : Summable (fun n : ℕ => ((n+1+1 : ℕ):ℝ)^(-5/4:ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective (show Function.Injective
      (fun n : ℕ => n+1+1) from fun i j h => by simp at h; exact h)
  refine (h.tsum_le_tsum_of_inj e he (fun _ _ => by positivity) ?_
    (hu.mul_left (T.g * 4:ℝ))).trans ?_
  · intro i; rw [eq]; exact T.atom_bd i
  · rw [tsum_mul_left]
    nlinarith [baseline]

theorem norm_Q (z : ℂ) (hz : 1 ≤ z.re) : ‖T.Q z‖ ≤ T.g * 18 := by
  simpa using T.universal_tail z hz 1 one_pos ∅
    (fun i _ => by exact_mod_cast primeBand.size_pos i)

theorem v_bound : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.re →
    |T.v z| ≤ C * Real.exp (-z.re/2) := by
  let C := ∑' i, ‖amp (↑) T.pitch i‖ * Real.exp (-(1:ℝ) * time (↑) i)
  have hC : 0 ≤ C := tsum_nonneg (by intro; positivity)
  refine ⟨C * 2, fun z hz => ?_⟩
  have hz' : 1/2 < z.re := by linarith
  obtain ⟨u,hs,hu⟩ := T.hasSum_amp z hz'
  rw [T.spectrum.matches_log hz']
  change |Real.log ‖T.D.L _‖| ≤ _
  rw [← hu, Complex.norm_exp, Real.log_exp, Complex.neg_re, abs_neg]
  have he := tail_est _ z hz (T.radio.toCarrier.summable_amp (by norm_num)) _ hs
    2 (by norm_num) ∅ (fun i _ => by exact_mod_cast primeBand.size_ge i)
  rw [Finset.sum_empty, sub_zero] at he
  rw [mul_assoc]
  refine (Complex.abs_re_le_norm _).trans (he.trans (mul_le_mul_of_nonneg_left ?_ hC))
  rw [Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
  conv_rhs => lhs; rw [← Real.exp_log (by norm_num:0 < (2:ℝ))]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [Real.one_sub_inv_le_log_of_pos (x:=2) (by norm_num)])

/-- Partial series in the rectangular cutoff used for finite Euler data. -/
def qcut (b : ℕ) (z : ℂ) : ℂ :=
  -∑ p ∈ (Finset.range (b+1)).filter Nat.Prime,
   ∑ j ∈ Finset.Icc 1 b,
     Real.log (p:ℝ) * (T.t p j:ℂ) * Complex.exp (-(1+z)*Real.log (p:ℝ)) ^ j

private theorem term (p : Nat.Primes) (j : ℕ) (z : ℂ) :
    atom (↑) T.pitch (p,j) * Complex.exp (-z * time (↑) (p,j)) =
      -(Real.log (p:ℝ) * (T.t p (j+1):ℂ) * Complex.exp (-(1+z)*Real.log (p:ℝ)) ^ (j+1)) := by
  have he : Complex.exp (-(1+z)*Real.log (p:ℝ)) ^ (j+1) =
      (size (↑) (p,j) : ℂ)⁻¹ * Complex.exp (-z * time (↑) (p,j)) := by
    have et : Complex.exp (time (↑) (p,j)) = (size (↑) (p,j) : ℂ) := by
      rw [← Complex.ofReal_exp, primeBand.exp_time]; simp
    rw [← et, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    rw [time_eq]
    push_cast
    ring
  rw [he, atom, pitch]
  ring

private def ps (b : ℕ) : Finset Nat.Primes :=
  (Finset.range (b+1)).subtype Nat.Prime

private theorem mem_ps {b : ℕ} {p : Nat.Primes} : p ∈ ps b ↔ p.val ∈ Finset.range (b+1) :=
  Finset.mem_subtype

private def rect (b : ℕ) : Finset Idx :=
  ps b ×ˢ Finset.range b

private theorem outside_rect (b : ℕ) : ∀ i ∉ rect b, (b:ℝ) ≤ size (↑) i := by
  rintro ⟨p,j⟩ h
  simp [rect, mem_ps] at h
  change _ ≤ ((p.val^(j+1):ℕ):ℝ)
  norm_cast
  have h1 := Nat.lt_pow_self (n:=j+1) p.prop.one_lt
  have h2 : p.val ≤ p.val^(j+1) := Nat.le_self_pow (Nat.succ_ne_zero j) p.val
  omega

private theorem sum_rect (b : ℕ) (z : ℂ) :
    ∑ i ∈ rect b, atom (↑) T.pitch i * Complex.exp (-z * time (↑) i) = T.qcut b z := by
  rw [rect, Finset.sum_product, qcut, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro p hp
    exact Finset.mem_filter.mpr ⟨mem_ps.mp hp, p.property⟩
  · intro p hp
    obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
    exact ⟨⟨p,h⟩, mem_ps.mpr hp, rfl⟩
  intro p _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun j _ => j+1)
    (by simp) (by simp) ?_ (fun j _ => T.term p j z)
  rintro (_|j) hj
  · simp at hj
  exact ⟨j, Finset.mem_range.mpr (Finset.mem_Icc.mp hj).2, rfl⟩

theorem qcut_bound : ∃ C : ℝ, ∀ b : ℕ, 2 ≤ b → ∀ z : ℂ, 3 ≤ z.re →
    dist (T.Q z) (T.qcut b z) ≤ C * (b:ℝ) ^ (-(z.re-3)) := by
  refine ⟨T.g * 18, fun b hb z hz => ?_⟩
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  rw [dist_eq_norm, ← sum_rect]
  exact (T.universal_tail z (by linarith) b (by linarith) _ (outside_rect b)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb' (by linarith))
      (by positivity))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target
