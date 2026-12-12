module

import all OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI

/-!
# Chebotarev lower bound from the prime-weight analytic input

Use the Wiener–Ikehara style theorem already in `OAI.NumberTheory.Transcendence` to get
the asymptotic for partial sums with weight `p * w p`. We need only the
lower-bound consequence of partial summation, so we subdivide into
short logarithmic intervals and estimate the factor `1 / p` from below.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT

namespace ChebAux

variable {w : Nat.Primes → ℝ} {a b t s : ℝ}

def segment (s a : ℝ) : Finset Nat.Primes :=
  primes ⌊a / s⌋₊

lemma mem_segment {p : Nat.Primes} (hs : 0 < s) :
    p ∈ segment s a ↔ s * (p.val : ℝ) ≤ a := by
  rw [segment, mem_primes, Nat.le_floor_iff' p.prop.ne_zero, le_div_iff₀' hs]

lemma segment_mono (hs : 0 < s) (h : a ≤ b) :
    segment s a ⊆ segment s b :=
  fun _ hp ↦ (mem_segment hs).mpr (((mem_segment hs).mp hp).trans h)

structure DensityOne (w : Nat.Primes → ℝ) : Prop where
  nn : ∀ p, 0 ≤ w p
  limit {a : ℝ} : 0 < a →
    Tendsto (fun s ↦ ∑ p ∈ segment s a, s * p.val * w p) (𝓝[>] 0) (𝓝 a)

lemma DensityOne.of_boundary (nn : ∀ p, 0 ≤ w p)
    {m : Nat.Primes → ℝ} {C : ℝ} (hm : Tauberian.Weight m C)
    (eq : ∀ p, (p.val : ℝ) * w p = m p * log p.val)
    (bd : Boundary m) : DensityOne w where
  nn := nn
  limit {a} ha := by
    have tendsto : Tendsto (fun s ↦ a / s) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop ha
    have h := ((hm.theta_tendsto bd).comp tendsto).const_mul a
    rw [mul_one] at h
    apply h.congr'
    filter_upwards with s
    simp only [Function.comp_apply, div_div_eq_mul_div, Tauberian.theta,
      segment, mul_assoc, eq, ← Finset.mul_sum]
    field_simp

/-- On a short interval, use `sp ≤ b` to pass to the logarithmic weight. -/
lemma DensityOne.short (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : b * t ≤ a) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  have hb := ha.trans hab
  have hlog : b * (t * (log b - log a)) < b - a := by
    rw [← mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht
      (sub_nonneg.mpr (log_le_log ha hab.le)))
    rw [← log_div hb.ne' ha.ne', ← lt_div_iff₀' ha, sub_div, div_self ha.ne']
    exact log_lt_sub_one_of_pos (div_pos hb ha) ((one_lt_div ha).mpr hab).ne'
  filter_upwards [self_mem_nhdsWithin, ((hw.limit hb).sub (hw.limit ha)).eventually
    (lt_mem_nhds hlog)] with s hs hs'
  rw [← mul_le_mul_iff_right₀ hb]
  apply le_trans (le_of_lt hs')
  rw [← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le),
    ← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le), Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
    ((mem_segment hs).mp (Finset.mem_sdiff.mp hp).1) (hw.nn p)

/-- Subdivide into short intervals with endpoint ratio `≤ 1/t` (for positive `t`). -/
lemma DensityOne.interval (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : t < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha (ha.trans hab)) ht
  rw [lt_div_iff₀' (ha.trans hab)] at hn
  induction n generalizing b with
  | zero => simp [not_lt_of_ge hab.le] at hn
  | succ n ih =>
    rcases le_or_gt (b * t) a with h | h
    · exact hw.short ha hab h
    have h' : b * t < b := mul_lt_of_lt_one_right (ha.trans hab) ht
    rw [pow_succ', ← mul_assoc] at hn
    filter_upwards [ih h hn, hw.short (ha.trans h) h' le_rfl] with _ h1 h2
    linarith only [h1, h2]

variable {d : ℕ} {r : ℂ → ℂ}

/-- Put the residue-one boundary hypothesis of `Tauberian` in the weight
convention of this proof. Our `w` includes the `log p / p` scale. -/
lemma densityOne (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    DensityOne (fun p ↦ d * w p) := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have pp (p : Nat.Primes) : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  have lp (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.prop.one_lt)
  let m (p : Nat.Primes) := p.val * (d * w p) / log p.val
  have eq (p : Nat.Primes) : m p * log p.val = p.val * (d * w p) :=
    div_mul_cancel₀ _ (lp p).ne'
  have nn (p : Nat.Primes) : 0 ≤ d * w p := mul_nonneg dp.le (hw.nonneg _)
  have hm : Tauberian.Weight m d := by
    refine ⟨fun p ↦ div_nonneg (mul_nonneg (pp p).le (nn p)) (lp p).le,
      fun p ↦ (div_le_iff₀ (lp p)).mpr ?_, dp.le⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (pp p)).mp (hw.le p)) dp.le
  apply DensityOne.of_boundary nn hm (fun p ↦ (eq p).symm)
  obtain ⟨F, hF, hsum⟩ := hw.hasResidues
  have r1 : r 1 = 1 / d := (hw.boundary 1 rfl).trans (ite_eq_left rfl)
  refine ⟨fun z ↦ d * (F z - r 1 / (z - 1)), fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · change 1 ≤ z.re at hz
    have h := (hF z ((by norm_num : (1 : ℝ) / 2 < 1).trans_le hz)).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.const_mul
    by_cases e : z = 1
    · subst z; exact h
    have rz : r z = 0 := by
      rcases hz.eq_or_lt with hz | hz
      · exact (hw.boundary z hz.symm).trans (ite_eq_right e)
      exact (hsum z hz).1
    simp only [rz, zero_div, sub_zero] at h
    exact h.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr e))
  · have hdz : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp only
    rw [mul_sub, ← mul_div_assoc, r1, mul_one_div_cancel hdz, sub_add_cancel]
    apply ((hsum z hz).2.mul_left (d : ℂ)).congr_fun
    intro p
    rw [eq, sub_eq_add_neg, add_mul, one_mul, Complex.exp_add, ← Complex.ofReal_exp,
      exp_log (pp p), Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast d]
    ring

lemma exists_aux_prime (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    ∀ᶠ x in atTop, ∃ p : Nat.Primes, x ≤ log p.val ∧ log p.val ≤ 2 * x ∧ w p ≠ 0 := by
  have he := one_lt_exp_iff.mpr (show (0 : ℝ) < 1 from zero_lt_one)
  have hint := (densityOne hd hw).interval zero_lt_one he
    (show (1 : ℝ) / 2 < 1 from one_half_lt_one)
  have ht : Tendsto (fun x ↦ exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ ↦ exp_pos _⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually hint] with x hx h
  have hs := exp_pos (-x)
  rw [log_exp, log_one, ← Finset.sum_sdiff_eq_sub (segment_mono hs he.le)] at h
  obtain ⟨p, hp, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((lt_of_lt_of_le (by norm_num) h).ne')
  rw [Finset.mem_sdiff, mem_segment hs, mem_segment hs, not_le] at hp
  have lower := log_pos hp.2
  have upper := log_le_log (zero_lt_one.trans hp.2) hp.1
  rw [log_mul hs.ne' (Nat.cast_ne_zero.mpr p.prop.ne_zero), log_exp] at lower upper
  rw [log_exp] at upper
  exact ⟨p, by linarith, by linarith, right_ne_zero_of_mul hw⟩

lemma band (hd : 0 < d) (hw : PrimeAnalytic w r d) (B : Band)
    {c : ℝ} (hc : c < B.logLength / d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s w := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨t, ht, hct⟩ : ∃ t : ℝ, t < 1 ∧ d * c < t * B.logLength := by
    have hlim : Tendsto (fun t ↦ t * B.logLength) (𝓝[<] 1) (𝓝 B.logLength) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (show Tendsto id (𝓝 (1 : ℝ)) _ from tendsto_id) (s := Set.Iio 1)).mul_const B.logLength
    exact (eventually_mem_nhdsWithin.and
      (hlim.eventually (lt_mem_nhds ((lt_div_iff₀' dp).mp hc)))).exists
  have dens := densityOne hd hw
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset B.intervals).mpr
    fun i hi ↦ dens.interval (B.pos i hi) (B.lt i hi) ht] with s hs h
  let U (i : ℝ × ℝ) := segment s i.2 \ segment s i.1
  have mem {i} {p} (hp : p ∈ U i) :
      s * p.val ∈ Set.Ioc i.1 i.2 :=
    ⟨lt_of_not_ge (fun h ↦ (Finset.mem_sdiff.mp hp).2 ((mem_segment hs).mpr h)),
      (mem_segment hs).mp (Finset.mem_sdiff.mp hp).1⟩
  have disj : (B.intervals : Set _).PairwiseDisjoint U := by
    intro i hi j hj hij
    refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
    rcases B.separated i hi j hj hij with h | h
    · exact (mem hpj).1.not_ge ((mem hpi).2.trans h)
    · exact (mem hpi).1.not_ge ((mem hpj).2.trans h)
  apply (mul_le_mul_iff_right₀ dp).mp
  calc
    d * c ≤ t * B.logLength := hct.le
    _ ≤ ∑ p ∈ B.intervals.biUnion U, d * w p := by
      rw [Band.logLength, Finset.mul_sum, Finset.sum_biUnion disj]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      dsimp only [U]
      rw [Finset.sum_sdiff_eq_sub (segment_mono hs (B.lt i hi).le)]
      exact h i hi
    _ ≤ d * B.weight s w := by
      rw [Band.weight, Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ dens.nn p)
      obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
      exact B.mem_primes.mpr (B.interval_subset hi (Set.Ioc_subset_Icc_self (mem hp)))

end ChebAux

/-- Chebotarev input for activation. -/
public theorem chebotarev (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : FrobAnalytic K) : Chebotarev K where
  band g B := by
    obtain ⟨r, hr⟩ := h g
    exact ChebAux.band Module.finrank_pos hr B
  auxPrime := by
    obtain ⟨r, hr⟩ := h 1
    filter_upwards [(tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).eventually
      (ChebAux.exists_aux_prime Module.finrank_pos hr)] with m hm
    obtain ⟨p, h₁, h₂, hp⟩ := hm
    refine ⟨p, h₁, h₂, ?_⟩
    by_contra hsplit
    exact hp (by rw [primeWeight, mass_one, ite_eq_right hsplit, zero_mul])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
