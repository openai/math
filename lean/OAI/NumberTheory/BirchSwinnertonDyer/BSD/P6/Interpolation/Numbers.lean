module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Arithmetic samples and bounded denominators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set


local instance (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.prop⟩

abbrev Inventory := Nat.Primes → ℤ

/-- The sample ratio c measured by arithmetic volume: ℒ the
(absolute) punctured L-value, D absolute period, m an inventory of
local Selmer indices. -/
structure Computes (c ℒ D : ℝ) (m : Inventory) : Prop where
  c_pos : 0 < c
  D_pos : 0 < D
  witness : ∃ r : ℚ, 0 < r ∧ (∀ p : Nat.Primes, padicValRat p r = m p) ∧ c * D * r = ℒ

/-- A bounded denominator on some infinite progression. -/
def BoundedDenom (f : ℕ → ℝ) : Prop :=
  ∃ a b d : ℕ, 0 < b ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, d * f (a + b*n) = z


lemma int_of_nonneg_val (r : ℚ) (h : ∀ p : Nat.Primes, 0 ≤ padicValRat p r) :
    ∃ z : ℤ, (z : ℚ) = r := by
  refine ⟨_, (r.den_eq_one_iff).mp ?_⟩
  by_contra ne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  have : Fact p.Prime := ⟨hp⟩
  have h₁ : 1 ≤ padicValNat p r.den :=
    (padicValNat_dvd_iff_le r.den_pos.ne').mp (by simpa)
  have h₀ : padicValNat p r.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd fun hd' =>
    hp.ne_one (Nat.eq_one_of_dvd_one (r.reduced ▸ Nat.dvd_gcd hd' hd))
  specialize h ⟨p,hp⟩
  change 0 ≤ (padicValNat p r.num.natAbs : ℤ) - padicValNat p r.den at h
  omega

lemma le_of_val {r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ p : Nat.Primes, padicValRat p r ≤ padicValRat p s) :
    r ≤ s := by
  obtain ⟨z,hz⟩ := int_of_nonneg_val (s / r) fun p => by
    rw [padicValRat.div hs.ne' hr.ne']
    exact sub_nonneg.mpr (h p)
  rw [← one_le_div hr, ← hz]
  have : (0:ℚ) < z := hz.symm ▸ div_pos hs hr
  have : 0 < z := by exact_mod_cast this
  exact_mod_cast (show 1 ≤ z by omega)

lemma eq_of_val {r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (h : ∀ p : Nat.Primes, padicValRat p r = padicValRat p s) :
    r = s :=
  le_antisymm (le_of_val hr hs fun p => (h p).le) (le_of_val hs hr fun p => (h p).ge)

lemma eventually_valNat (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, padicValNat p n = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have : ∀ᶠ p : Nat.Primes in cofinite, n < p :=
    ((finite_Iic n).preimage Subtype.val_injective.injOn).subset (fun p hp => show (p:ℕ) ≤ n from le_of_not_gt hp)
  exact this.mono fun _ hp =>
    padicValNat.eq_zero_of_not_dvd (fun h => hp.not_ge (Nat.le_of_dvd hn h))

lemma eventually_val (r : ℚ) : ∀ᶠ p : Nat.Primes in cofinite, padicValRat p r = 0 := by
  filter_upwards [eventually_valNat r.num.natAbs, eventually_valNat r.den] with p hn hd
  simp [padicValRat, padicValInt, hn, hd]


private lemma part_pos (m : Inventory) (s : Finset Nat.Primes) :
    0 < ∏ q ∈ s, (q : ℚ) ^ m q :=
  Finset.prod_pos fun q _ => zpow_pos (by exact_mod_cast q.prop.pos) _

private lemma part_val (m : Inventory) (s : Finset Nat.Primes) (p : Nat.Primes) :
    padicValRat p (∏ q ∈ s, (q : ℚ) ^ m q) = if p ∈ s then m p else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq, padicValRat.mul
      (zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero)) (part_pos _ _).ne',
      ih, padicValRat.zpow]
    by_cases he : p = q
    · subst q
      rw [padicValRat.self p.prop.one_lt]
      simp [hq]
    rw [padicValRat.of_nat, padicValNat_primes (Subtype.val_injective.ne he)]
    simp [he]

/-- Factor built from a finite inventory. -/
def factor (m : Inventory) : ℚ :=
  ∏ᶠ p : Nat.Primes, (p : ℚ) ^ m p

lemma factor_eq {m : Inventory} (h : m.HasFiniteSupport) :
    factor m = ∏ p ∈ h.toFinset, (p : ℚ) ^ m p :=
  finprod_eq_prod_of_mulSupport_subset _ (fun p hp => Set.Finite.mem_toFinset h |>.mpr
    (fun he => hp (by dsimp; rw [he, zpow_zero])))

lemma factor_pos {m : Inventory} (h : m.HasFiniteSupport) :
    0 < factor m := by rw [factor_eq h]; exact part_pos ..

lemma factor_val {m : Inventory} (h : m.HasFiniteSupport) (p : Nat.Primes) :
    padicValRat p (factor m) = m p := by
  rw [factor_eq h, part_val]
  by_cases hp : m p = 0 <;> simp [hp]

namespace Computes

variable {m : Inventory} {c ℒ D : ℝ}

lemma hasFiniteSupport (h : Computes c ℒ D m) :
    m.HasFiniteSupport := by
  obtain ⟨r,-,e,-⟩ := h.witness
  change ∀ᶠ p in cofinite, m p = 0
  simp_rw [← e]
  exact eventually_val r

lemma eq (h : Computes c ℒ D m) : c * D * factor m = ℒ := by
  obtain ⟨r,hr,e,rfl⟩ := h.witness
  rw [eq_of_val (factor_pos h.hasFiniteSupport) hr (fun p =>
    (factor_val h.hasFiniteSupport p).trans (e p).symm)]

lemma pos (h : Computes c ℒ D m) : 0 < ℒ := by
  rw [← h.eq]
  exact mul_pos (mul_pos h.c_pos h.D_pos) (by exact_mod_cast factor_pos h.hasFiniteSupport)

/-- If the L-value is rational in units of the period, read the
sample ratio rationally and compute its valuations. -/
lemma rational (h : Computes c ℒ D m) {r : ℚ} (he : ℒ = D * r) :
    ∃ q : ℚ, (q : ℝ) = c ∧
      ∀ p : Nat.Primes, padicValRat p q = padicValRat p r - m p := by
  have hr : r ≠ 0 := by rintro rfl; exact h.pos.ne' (by simp [he])
  obtain ⟨u,hu,e,eq⟩ := h.witness
  refine ⟨r/u, ?_, fun p => by rw [padicValRat.div hr hu.ne',e]⟩
  rw [Rat.cast_div, div_eq_iff (by positivity), ← mul_right_inj' h.D_pos.ne', ← he, ← eq]
  ring

lemma val (h : Computes c ℒ D m) {r : ℚ} (he : ℒ = D * r)
    {q : ℚ} (hc : (q : ℝ) = c) (p : Nat.Primes) :
    padicValRat p q = padicValRat p r - m p := by
  obtain ⟨q', hq', e⟩ := h.rational he
  rw [Rat.cast_injective (α := ℝ) (hc.trans hq'.symm), e]

/-- Descend from scaled symbols. -/
lemma rescale {m' : Inventory} {D' : ℝ} (h : Computes c ℒ D m)
    (r : ℚ) (hr : 0 < r) (hD : D = D' * r)
    (hm : ∀ p : Nat.Primes, m p = m' p - padicValRat p r) :
    Computes c ℒ D' m' := by
  obtain ⟨u,hu,e,eq⟩ := h.witness

  have hD' : 0 < D' := pos_of_mul_pos_left (hD ▸ h.D_pos) (by positivity)
  refine ⟨h.c_pos, hD', u*r, mul_pos hu hr,
    fun p => by rw [padicValRat.mul hu.ne' hr.ne', e, hm, sub_add_cancel], ?_⟩
  rw [Rat.cast_mul, ← eq, hD]; ring

/-- Descend from larger puncture set. -/
lemma divide {m' : Inventory} {ℒ' : ℝ} (h : Computes c ℒ D m)
    (r : ℚ) (hr : 0 < r) (he : ℒ = r * ℒ')
    (hm : ∀ p : Nat.Primes, m p = m' p + padicValRat p r) :
    Computes c ℒ' D m' := by
  obtain ⟨u,hu,e,eq⟩ := h.witness
  refine ⟨h.c_pos, h.D_pos, u/r, div_pos hu hr,
    fun p => by rw [padicValRat.div hu.ne' hr.ne', e, hm, add_sub_cancel_right], ?_⟩
  rw [Rat.cast_div, ← mul_div_assoc, eq, he, mul_div_cancel_left₀ _ (by positivity)]

end Computes

namespace BoundedDenom

variable {f : ℕ → ℝ}

/-- Local denominators along progressions. The progression `a+b*n` is common,
and can be further restricted at each bad prime. -/
lemma of_local (a b : ℕ) (hb : 0 < b)
    (hrat : ∀ n, ∃ q : ℚ, (q : ℝ) = f (a+b*n))
    (hgood : ∀ᶠ p : Nat.Primes in cofinite, ∀ n (q : ℚ),
      (q : ℝ) = f (a+b*n) → 0 ≤ padicValRat p q)

    (hloc : ∀ p : Nat.Primes, ∃ (step : ℕ) (lb : ℤ), 0 < step ∧
      ∀ n (q : ℚ), (q : ℝ) = f (a+b*(step*n)) → lb ≤ padicValRat p q) :
    BoundedDenom f := by
  obtain ⟨s,hs⟩ := Filter.mem_cofinite.mp hgood |>.exists_finset_coe
  choose step lb hstep hlb using hloc
  let N := ∏ p ∈ s, step p
  let d := ∏ p ∈ s, p.val ^ (-lb p).toNat
  have hN : 0 < N := Finset.prod_pos (fun _ _ => hstep _)
  have hd : 0 < d := Finset.prod_pos (fun _ _ => pow_pos (Nat.Prime.pos (Subtype.property _)) _)
  refine ⟨a,b*N,d,mul_pos hb hN,hd,Eventually.of_forall fun n => ?_⟩
  rw [mul_assoc]
  obtain ⟨q,hq⟩ := hrat (N*n)
  suffices h : ∀ p : Nat.Primes, 0 ≤ padicValRat p (d*q) by
    obtain ⟨z,hz⟩ := int_of_nonneg_val _ h
    exact ⟨z, by rw [← hq]; exact_mod_cast hz.symm⟩
  intro p
  by_cases hq0 : q = 0
  · simp [hq0]
  rw [padicValRat.mul (by positivity) hq0,padicValRat.of_nat]
  by_cases hp : p ∈ s
  · obtain ⟨k,hk⟩ : step p ∣ N := Finset.dvd_prod_of_mem _ hp
    rw [hk,mul_assoc] at hq
    have lower := hlb p _ q hq

    have : (-lb p).toNat ≤ padicValNat p d :=
      (padicValNat_dvd_iff_le hd.ne').mp
        (Finset.dvd_prod_of_mem (fun t : Nat.Primes => t.val ^ (-lb t).toNat) hp)
    omega
  · change p ∉ (s : Set Nat.Primes) at hp
    rw [hs, notMem_compl_iff] at hp
    exact add_nonneg (by positivity) (hp _ q hq)

open scoped Topology

lemma progression_tendsto (a : ℕ) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n => a+b*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_left _ _ |>.trans' (Nat.le_mul_of_pos_left n hb))
    tendsto_id

private lemma discrete_lim {x : ℝ} (hf : Tendsto f atTop (𝓝 x))
    (hi : ∀ᶠ n in atTop, ∃ z : ℤ, f n = z) :
    ∀ᶠ n in atTop, f n = x := by
  have hc := Int.isClosedEmbedding_coe_real.isClosedMap
    {z : ℤ | (z : ℝ) ≠ x} (isClosed_discrete _)
  filter_upwards [hi, hf.eventually (hc.isOpen_compl.eventually_mem (by simp))]
    with n ⟨z,hz⟩ hx
  by_contra he
  exact hx ⟨z, fun e => he (hz.trans e), hz.symm⟩

lemma progression (h : BoundedDenom f) (hl : Tendsto f atTop (𝓝 1)) :
    ∃ a b : ℕ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, f (a+b*n) = 1 := by
  obtain ⟨a,b,d,hb,hd,h⟩ := h
  refine ⟨a,b,hb,?_⟩
  have ht : Tendsto (fun n => f (a+b*n)) atTop (𝓝 1) :=
    hl.comp (progression_tendsto a hb)
  exact (discrete_lim (ht.const_mul (d : ℝ)) h).mono fun _ =>
    mul_left_cancel₀ (by positivity)

open Real

private lemma of_succ_eq {x : ℝ} (hf : Tendsto f atTop (𝓝 x))
    (h : ∀ᶠ n in atTop, f (n+1) = f n) :
    ∀ᶠ n in atTop, f n = x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have he : ∀ᶠ n in atTop, f n = f N := by
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hN n hn).trans ih
  rwa [tendsto_nhds_unique hf (tendsto_const_nhds.congr' (EventuallyEq.symm he))]

lemma binary (hl : Tendsto f atTop (𝓝 1)) (g : ℕ → ℝ)
    (a k : ℕ) (hk : 0 < k) (c : ℝ)
    (hc : ∀ n, g (a+k*(n+1)) - g (a+k*n) = c)
    (h : ∀ᶠ n in atTop, ∃ i : ℤ, f (a+k*n) * exp (g (a+k*n)) = (2 : ℝ)^i) :
    BoundedDenom f := by
  let u (n) := log (f (a+k*n))
  have ht : Tendsto (fun n => f (a+k*n)) atTop (𝓝 1) := hl.comp (progression_tendsto a hk)
  have hu : Tendsto u atTop (𝓝 (log 1)) := ht.log one_ne_zero
  have hp : ∀ᶠ n in atTop, 0 < f (a+k*n) := ht.eventually (lt_mem_nhds one_pos)
  have he : ∀ᶠ n in atTop, ∃ i : ℤ, u n + g (a+k*n) = i * log 2 := by
    filter_upwards [h,hp] with n ⟨i,hi⟩ hn
    exact ⟨i, by simpa [log_mul hn.ne' (exp_ne_zero _), log_zpow] using congrArg log hi⟩
  have hn := (log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  have hZ : ∀ᶠ n in atTop, ∃ i : ℤ, (u (n+1) - u n + c) / log 2 = i := by
    filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he] with n ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨j-i, (div_eq_iff hn).mpr ?_⟩
    rw [Int.cast_sub, sub_mul, ← hi, ← hj, ← hc n]
    ring
  have hv : Tendsto (fun n => u (n+1)) atTop (𝓝 (log 1)) := hu.comp (tendsto_add_atTop_nat 1)
  have h1 : ∀ᶠ n in atTop, u n = log 1 := by
    apply of_succ_eq hu
    filter_upwards [discrete_lim (((hv.sub hu).add_const c).div_const _) hZ] with n hne
    exact sub_eq_zero.mp (by simpa [hn] using hne)
  refine ⟨a,k,1,hk,by decide,?_⟩
  filter_upwards [hp,h1] with n hn he
  exact ⟨1, by simpa [u, exp_log hn] using congrArg exp he⟩

end BoundedDenom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
