module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Abel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Regular
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The Möbius sum: cancellation and absolutely convergent Dirichlet series
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open LSeries

def downs (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d^2 ∣ n)

/-- The Möbius sieve in the definition of b; `z` is a scalar. -/
def sieve (z : ℂ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  z * ∑ d ∈ downs n, mu d * a (n/d^2)

lemma mem_downs {d n : ℕ} : d ∈ downs n ↔ d^2 ∈ n.divisors := by
  simp only [downs, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(dvd_pow_self d two_ne_zero).trans h.1, h.2⟩, h.1⟩⟩

variable {a : ℕ → ℂ} {x : ℝ}

lemma cum_sieve (z : ℂ) (a : ℕ → ℂ) (hx : 0 ≤ x) :
    cum (sieve z a) x =
      z * ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, mu d * cum a (x / d^2) := by
  have lim {d k : ℕ} (hd : 0 < d) :
      k ≤ ⌊x / (d:ℝ)^2⌋₊ ↔ d^2 * k ≤ ⌊x⌋₊ := by
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀' (by positivity),
      Nat.le_floor_iff hx, Nat.cast_mul, Nat.cast_pow]
  unfold cum sieve
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 / p.2^2⟩)
    (fun p _ => ⟨p.1^2 * p.2, p.1⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [Finset.mem_sigma, Finset.mem_Icc, mem_downs, Nat.mem_divisors]
  · rintro ⟨n, d⟩ ⟨⟨hn, hn'⟩, dvd, _⟩
    dsimp only at hn hn' dvd ⊢
    have hd : 0 < d := Nat.pos_of_dvd_of_pos ((dvd_pow_self d two_ne_zero).trans dvd) hn
    have le := Nat.le_of_dvd hn dvd
    refine ⟨⟨hd, Nat.le_floor ?_⟩, Nat.div_pos le (by positivity), (lim hd).mpr ?_⟩
    · rw [Real.le_sqrt (by positivity) hx, ← Nat.cast_pow]
      exact (Nat.le_floor_iff hx).mp (le.trans hn')
    · rwa [Nat.mul_div_cancel' dvd]
  · rintro ⟨d, k⟩ ⟨⟨hd, _⟩, hk, le⟩
    have h : 0 < d^2*k := mul_pos (pow_pos hd _) hk
    exact ⟨⟨h, (lim hd).mp le⟩, dvd_mul_right .., h.ne'⟩
  · intro p hp; rw [Nat.mul_div_cancel' hp.2.1]
  · intro p hp; rw [Nat.mul_div_cancel_left _ (pow_pos hp.1.1 _)]

structure ArcSum (a : ℕ → ℂ) (A : ℝ) : Prop where
  nn : 0 ≤ A
  bound (x : ℝ) (hx : 1 ≤ x) : ‖cum a x‖ ≤ A * Real.sqrt x * (1 + Real.log x)

variable {A Z : ℝ} {z : ℂ}

lemma ArcSum.cancel (ha : ArcSum a A) (hz : ‖z‖ ≤ Z) :
    Cancellation (sieve z a) (Z * A) := by
  have := ha.nn
  have := (norm_nonneg _).trans hz
  refine ⟨by simp [sieve, downs], by positivity, fun x hx => ?_⟩
  have xp := zero_lt_one.trans_le hx
  have := Real.log_nonneg hx
  let D := A * Real.sqrt x * (1 + Real.log x)
  have bd (d : ℕ) (hd : d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊) :
      ‖mu d * cum a (x / d^2)‖ ≤ D * (d:ℝ)⁻¹ := by
    obtain ⟨dl, du⟩ := Finset.mem_Icc.mp hd
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast dl
    have dp := zero_lt_one.trans_le d1
    have lo : 1 ≤ x / d^2 := by
      rw [one_le_div (by positivity), ← Real.le_sqrt dp.le xp.le]
      exact (Nat.le_floor_iff (by positivity)).mp du
    have up : x / d^2 ≤ x := div_le_self xp.le (one_le_pow₀ d1)
    have hm : ‖mu d‖ ≤ 1 := by
      rw [mu, norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    grw [norm_mul, hm, ha.bound _ lo, Real.log_le_log (by positivity) up,
      Real.sqrt_div xp.le, Real.sqrt_sq dp.le]
    exact le_of_eq (by unfold D; ring)
  have hs := harmonic_floor_le_one_add_log (Real.sqrt x) (Real.one_le_sqrt.mpr hx)
  rw [harmonic_eq_sum_Icc, Real.log_sqrt xp.le] at hs
  push_cast at hs
  have hs := hs.trans (show _ ≤ 1 + Real.log x by linarith)
  have : 0 ≤ D := by unfold D; positivity
  grw [cum_sieve _ _ xp.le, norm_mul, hz, norm_sum_le, Finset.sum_le_sum bd,
    ← Finset.mul_sum, hs]
  exact le_of_eq (by unfold D loss; ring)

private def liftMu (z : ℂ) (n : ℕ) :=
  if n.sqrt ^ 2 = n then z * mu n.sqrt else 0

private lemma root_sq (n : ℕ) : Nat.sqrt (n^2) = n := by rw [sq, Nat.sqrt_eq]

private lemma eq_conv (z : ℂ) (a : ℕ → ℂ) :
    sieve z a = convolution (liftMu z) a := by
  ext1 n
  simp only [convolution_def]
  rw [Nat.sum_divisorsAntidiagonal (fun d k => liftMu z d * a k)]
  unfold liftMu sieve
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij' (fun d _ => d^2) (fun d _ => d.sqrt) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_filter, mem_downs, root_sq, mul_assoc]
  all_goals grind

variable {w : ℂ}

private lemma lift_has (z : ℂ) (hw : 1 < w.re) :
    LSeriesHasSum (liftMu z) (w/2) (z * LSeries mu w) := by
  have inj : Function.Injective (fun n : ℕ => n^2) :=
    Function.LeftInverse.injective root_sq
  unfold LSeriesHasSum
  refine (inj.hasSum_iff ?_).mp ?_
  · intro n hn
    have e : n.sqrt ^ 2 ≠ n := fun h => hn ⟨_, h⟩
    simp [term_def, liftMu, e]
  · have h : HasSum (term mu w) (LSeries mu w) := (mu_sum hw).LSeriesHasSum
    convert! h.mul_left z using 1
    ext1 d
    simp only [Function.comp_apply, term_def, liftMu, root_sq, _root_.ite_true]
    by_cases e : d = 0
    · simp [e]
    rw [_root_.ite_eq_right (pow_ne_zero _ e), _root_.ite_eq_right e, Nat.cast_pow, sq]
    have he := mul_cpow_ofReal_nonneg (by positivity : 0 ≤ (d:ℝ)) (by positivity : 0 ≤ (d:ℝ)) (w/2)
    rw [ofReal_natCast, ← cpow_add _ _ (by exact_mod_cast e), add_halves] at he
    rw [he, mul_div_assoc]

lemma sieve_has (hw : 1 < w.re) (ha : LSeriesSummable a (w/2)) :
    LSeriesHasSum (sieve z a) (w/2) (z * LSeries mu w * LSeries a (w/2)) := by
  rw [eq_conv]
  exact (lift_has z hw).convolution ha.LSeriesHasSum

lemma ArcSum.summable (ha : ArcSum a A) (hw : 3 < w.re) :
    LSeriesSummable a w := by
  have := ha.nn
  have bd (n : ℕ) : ‖cum a n‖ ≤ A * (n:ℝ)^2 := by
    rcases eq_or_ne n 0 with rfl|hne
    · simp [cum]
    have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have hp := zero_lt_one.trans_le hn
    refine (ha.bound n hn).trans ?_
    have l : 1 + Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos hp]
    have r : Real.sqrt n ≤ n := (Real.sqrt_le_left hp.le).mpr (by nlinarith)
    grw [l, r]
    exact le_of_eq (by ring)
  refine LSeriesSummable_of_le_const_mul_rpow hw ⟨2*A, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have e : a (m+1) = cum a ↑(m+1 : ℕ) - cum a ↑m := by
    unfold cum
    rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega)]
    abel
  change ‖a (m+1)‖ ≤ _
  rw [e, show (3:ℝ)-1=2 by norm_num, Real.rpow_two, mul_assoc, two_mul]
  refine (norm_sub_le ..).trans (add_le_add (bd _) ((bd _).trans ?_))
  gcongr
  exact Nat.le_succ _

private lemma tendsto_section {b : ℕ → ℂ} {D : ℂ} (h : LSeriesHasSum b (w/2) D) :
    Tendsto (fun X => sectionSum b X w) atTop (𝓝 D) := by
  change HasSum _ D at h
  have k : Tendsto (fun X : ℝ => ⌊X⌋₊ + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_nat_floor_atTop
  refine (h.tendsto_sum_nat.comp k).congr fun X => ?_
  simp only [Function.comp_apply, sectionSum]
  rw [show Finset.range (⌊X⌋₊ + 1) = Finset.Icc 0 ⌊X⌋₊ by ext; simp,
    Cancellation.sum_zero (by simp [term_def])]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h0 := Nat.ne_zero_of_lt (Finset.mem_Icc.mp hn).1
  simp [dpow, h0, cpow_neg, div_eq_mul_inv, mul_comm]

lemma ArcSum.right (ha : ArcSum a A) (z : ℂ) (hw : 6 < w.re) :
    series (sieve z a) w * riemannZeta w = z * LSeries a (w/2) := by
  have h1 : 1 < w.re := by linarith
  rw [tendsto_nhds_unique ((ha.cancel (z := z) le_rfl).tendsto_series h1)
    (tendsto_section (sieve_has h1 (ha.summable (by rw [div_ofNat_re]; linarith))))]
  linear_combination z * LSeries a (w/2) * zeta_mu h1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
