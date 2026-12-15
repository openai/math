module

public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology

/-- Denominator primes. -/
def denominators (I D : Band) : Finset Nat.Primes :=
  PrimeEstimate.primes (log (D.lo / I.lo)) \ PrimeEstimate.primes (log (D.hi / I.hi))

/-- Sum of logs of denominator primes. -/
def denLog (I D : Band) : ℝ :=
  ∑ p ∈ denominators I D, log p.val

variable {I D : Band} {p : Nat.Primes}

lemma prime_one_lt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt

lemma prime_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans (prime_one_lt p)

lemma prime_log_pos (p : Nat.Primes) : 0 < log p.val := log_pos (prime_one_lt p)

lemma mem_denominators :
    p ∈ denominators I D ↔
      p.val * I.lo ≤ D.lo ∧ D.hi < p.val * I.hi := by
  simp [denominators, PrimeEstimate.mem_primes, log_le_log_iff (prime_pos _) (div_pos D.pos I.pos),
    log_le_log_iff (prime_pos _) (div_pos D.hi_pos I.hi_pos),
    le_div_iff₀ I.pos, le_div_iff₀ I.hi_pos]

lemma denominators_band (hp : p ∈ denominators I D) : D ≤ I.scale _ (prime_pos p) :=
  Band.le_iff.mpr ⟨(mem_denominators.mp hp).1, (mem_denominators.mp hp).2.le⟩

lemma denominators_anti (I : Band) : Antitone (denominators I) := by
  intro D D' h p hp
  exact mem_denominators.mpr
    ⟨(mem_denominators.mp hp).1.trans (Band.le_iff.mp h).1,
      (Band.le_iff.mp h).2.trans_lt (mem_denominators.mp hp).2⟩

lemma denominators_large (I : Band) (A : ℝ) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ p ∈ denominators I D, A ≤ (p.val : ℝ) :=
  ⟨A * I.hi, fun D h _p hp => le_of_mul_le_mul_right
    (h.trans (D.lt.trans (mem_denominators.mp hp).2).le) I.hi_pos⟩

variable (h : PrimeEstimate.Result)
include h

private lemma theta_limit :
    Tendsto (fun x => (∑ p ∈ PrimeEstimate.primes (log x), log p.val) / x) atTop (𝓝 1) := by
  obtain ⟨c, hc, hc'⟩ := h.theta
  have hh : Tendsto (fun x => exp (-(c * √(log x)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      Tendsto.const_mul_atTop hc (tendsto_sqrt_atTop.comp tendsto_log_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually hc'] with x hx h'
  rw [exp_sub, exp_log hx] at h'
  rw [Real.norm_eq_abs, div_sub_one hx.ne', abs_div, abs_of_pos hx, exp_neg, div_le_iff₀ hx,
    mul_comm, ← div_eq_mul_inv]
  exact h'

omit h in
/-- A band of logarithmic length `g`, starting at `exp t`. -/
def logBand {g : ℝ} (hg : 0 < g) (t : ℝ) : Band :=
  ⟨exp t, exp g * exp t, exp_pos _, lt_mul_of_one_lt_left (exp_pos _) (one_lt_exp_iff.mpr hg)⟩

omit h in
@[simp] lemma logBand_lo {g : ℝ} (hg : 0 < g) (t : ℝ) :
    (logBand hg t).lo = exp t := rfl

omit h in
@[simp] lemma logBand_hi {g : ℝ} (hg : 0 < g) (t : ℝ) :
    (logBand hg t).hi = exp g * exp t := rfl

private lemma scale_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => (∑ p ∈ PrimeEstimate.primes (log (a * exp t)), log p.val) / exp t)
      atTop (𝓝 a) := by
  have hh := ((theta_limit h).comp (Tendsto.const_mul_atTop ha tendsto_exp_atTop)).mul_const a
  rw [one_mul] at hh
  refine Tendsto.congr' (.of_forall fun t => ?_) hh
  simp only [Function.comp_apply]
  field_simp

lemma denLog_limit (I : Band) {g : ℝ} (hg : 0 < g) (hg' : g < I.len) :
    Tendsto (fun t => denLog I (logBand hg t) / exp t)
      atTop (𝓝 (1 / I.lo - exp g / I.hi)) := by
  refine Tendsto.congr' (.of_forall fun t => ?_)
    ((scale_limit h (one_div_pos.mpr I.pos)).sub
      (scale_limit h (div_pos (exp_pos g) I.hi_pos)))
  have hratio : exp g / I.hi ≤ 1 / I.lo := by
    rw [div_le_div_iff₀ I.hi_pos I.pos, one_mul, ← le_div_iff₀ I.pos, ← Band.exp_len]
    exact exp_le_exp.mpr hg'.le
  dsimp only
  rw [denLog, denominators, logBand_lo, logBand_hi,
      show exp t / I.lo = _ from (one_div_mul_eq_div I.lo (exp t)).symm,
      mul_div_right_comm (exp g), Finset.sum_sdiff_eq_sub, sub_div]
  intro p hp
  rw [PrimeEstimate.mem_primes] at *
  exact hp.trans (log_le_log (mul_pos (div_pos (exp_pos g) I.hi_pos) (exp_pos t))
    (mul_le_mul_of_nonneg_right hratio (exp_pos t).le))

lemma denominators_sum_bound (I : Band) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      (∑ p ∈ denominators I D, log p.val / p.val) ≤ C := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((theta_limit h).eventually_le_const one_lt_two)
  have hlo := I.pos
  have hhi := I.hi_pos
  refine ⟨2 * I.hi / I.lo, by positivity, B * I.lo, ?_⟩
  intro D hD
  have h' := (div_le_iff₀ (div_pos D.pos I.pos)).mp (hB _ ((le_div_iff₀ I.pos).mpr hD))
  apply le_of_mul_le_mul_right _ (div_pos D.pos I.hi_pos)
  calc
    _ ≤ ∑ p ∈ denominators I D, log p.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (prime_pos p)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_iff₀ I.hi_pos).mpr (D.lt.trans (mem_denominators.mp hp).2).le)
        (prime_log_pos p).le
    _ ≤ 2 * (D.lo / I.lo) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun p _ _ => (prime_log_pos p).le)).trans h'
    _ = _ := by field_simp

end OAI.NumberTheory.Beal.NeutralSubstitution
