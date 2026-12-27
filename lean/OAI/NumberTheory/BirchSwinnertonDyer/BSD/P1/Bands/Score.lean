module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Front
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Places

/-!
# Collision powers and their score in the prime term

Rounds of the comparison, prime pool, digit count and width modulus.
Overlap scores from echoes of earlier intervals, by horizontal integration
on frequency shell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands

open Common H NumberField MeasureTheory Filter
open Real (exp log)

variable (K : Type) [Field K] [NumberField K] [Places K]

def clean : Set Nat.Primes :=
  {p | ∀ v : FPlace K, v.p = p → v.ramificationIdx ℚ = 1}

def cut : Set PrimeIndex := {j | j.1 ∈ clean K}

lemma tail :
    Summable (fun j : ↥((cut K)ᶜ) => primeWeight j) := by
  apply summable_primeWeight_of_finite
    ((show {v : FPlace K | v.ramificationIdx ℚ = 1}ᶜ |>.Finite from unram_places K).image FPlace.p)
  intro j m _
  by_contra out
  exact m (fun v vp => by_contra fun bad => out ⟨v, bad, vp⟩)

variable {K}

namespace Slot

variable (u : Slot K)
omit [Places K]

def widthLog : ℝ := log u.band.b / log 2

def powers : Finset ℕ+ :=
  (Finset.range ⌊u.widthLog⌋₊).map ⟨Nat.succPNat, Nat.succPNat_injective⟩

lemma in_powers {j : ℕ+} (le : j ≤ u.widthLog) : j ∈ u.powers := by
  have le' : (j:ℕ) ≤ ⌊u.widthLog⌋₊ := Nat.le_floor le
  obtain ⟨(_ | j), hj⟩ := j
  · exact False.elim ((lt_irrefl _) hj)
  exact Finset.mem_map.mpr ⟨j, Finset.mem_range.mpr le', rfl⟩

end Slot

structure Round (K : Type) [Field K] [NumberField K] where
  L : Plan K
  s : Finset ℝ
  t : ℝ

namespace Round

variable (r : Round K)

section

omit [Places K]

abbrev u : Slot K := r.L r.t

def Meets (j : PrimeIndex) : Prop :=
  ∃ t ∈ r.s, ∃ x, exp x ∈ (r.L t).band.range ∧
    exp (x + primeTime j) ∈ r.u.band.range

variable {r}

lemma Meets.le {j} (hj : r.Meets j) : primeTime j ≤ log r.u.band.b := by
  obtain ⟨t, _, x, a, b⟩ := hj
  rw [Real.le_log_iff_exp_le r.u.band.pos_b]
  apply (le_mul_of_one_le_left (Real.exp_pos _).le ((r.L t).start.trans a.1.le)).trans
  rw [← Real.exp_add]
  exact b.2.le

lemma Meets.log_le {j} (hj : r.Meets j) : log j.1 ≤ log r.u.band.b :=
  (log_le_primeTime _).trans hj.le

lemma Meets.power {j} (hj : r.Meets j) : j.2 ∈ r.u.powers := by
  apply r.u.in_powers
  rw [Slot.widthLog, le_div_iff₀ (Real.log_pos (by norm_num))]
  exact (mul_le_mul_of_nonneg_left (log_two_le_log_prime j.1) (by positivity)).trans hj.le

end

lemma finite_pool : {p ∈ clean K | ∃ j, r.Meets (p, j)}.Finite :=
  (finite_log_prime_le (log r.u.band.b)).subset fun _ ⟨_, _, h⟩ => h.log_le

def pool := r.finite_pool.toFinset

lemma mem_pool {p} : p ∈ r.pool ↔ p ∈ clean K ∧ ∃ j, r.Meets (p, j) :=
  r.finite_pool.mem_toFinset

def old := ∑ t ∈ r.s, (r.L t).m

/-- Digit count. -/
def k := r.u.m * r.old

def modulus := ∏ p ∈ r.pool, p.val ^ r.k

lemma modulus_pos : 0 < r.modulus :=
  Finset.prod_pos fun p _ => pow_pos p.2.pos _

def α (p : Nat.Primes) := 2 * r.u.m * exp (-r.t) * log p

omit [Places K] in
lemma α_pos (p) : 0 < r.α p :=
  mul_pos (mul_pos (mul_pos (by norm_num) r.u.mpos) (Real.exp_pos _)) (Ink.logp_pos p)

structure Valid : Prop where
  spaced : r.L.Spaced r.s
  starts : exp r.t / 2 ≤ r.u.band.a

omit [Places K] in
lemma Valid.fits {r : Round K} (h : r.Valid) (p : Nat.Primes) {w}
    (m : w ∈ r.u.band.range) :
    r.u.m * log p ≤ r.α p * w := by
  suffices r.u.m * log p = r.α p * (exp r.t / 2) by
    exact this.le.trans (mul_le_mul_of_nonneg_left (h.starts.trans m.1.le) (r.α_pos p).le)
  rw [α, Real.exp_neg]
  field_simp

variable [IsGalois ℚ K]

section
variable (v : FPlace K)

def want (j : ℕ) : Gal(K/ℚ) := (v.frobOver ℚ ^ j)⁻¹ * r.u.color

def score (j : ℕ) : ℝ :=
  log v.p * exp (-(j * log v.p)/2) *
    ∫ x, r.L.test r.s (r.want v j) (x - j * log v.p) * r.u.test r.u.color x

def hit (j : ℕ) (w : ℝ) := r.L.part r.s (r.want v j) (w / v.p ^ j)

@[fun_prop] lemma measurable_hit (j : ℕ) : Measurable (r.hit v j) := by
  unfold hit
  fun_prop

def price (j : ℕ) (w : ℝ) : ℝ :=
  log v.p * (r.u.part r.u.color w * r.hit v j w)

@[fun_prop] lemma measurable_price (j : ℕ) : Measurable (r.price v j) := by
  unfold price
  fun_prop

lemma outside (j : ℕ) {w : ℝ} (h : w ∉ r.u.band.range) :
    r.price v j w = 0 := by simp [price, Slot.part, h]

def shell (p : Nat.Primes) (e : Axis) : Shell p :=
  ⟨e, r.u.band.a, r.u.band.pos⟩

variable (e : Axis)

lemma score_eq (j : ℕ) :
    (∫ q, r.price v j (horizontal e q) ∂(r.shell v.p e).μ) =
      r.score v j := by
  calc
    _ = (∫ w in Set.Ioi 0, r.price v j w ∂Lam) := by
      refine ((r.shell v.p e).integral_positive (measurable_price ..)
        (fun w m => outside _ _ _ (fun hr => (r.u.band.pos.trans hr.1).not_gt m))).trans ?_
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun w => ?_)
      by_cases mem : w ∈ r.u.band.range
      · have le : (2:ℝ) ≤ v.p := by exact_mod_cast v.p.2.two_le
        rw [Set.indicator_of_mem, Set.indicator_of_mem (Set.mem_Ioi.mpr (r.u.band.pos.trans mem.1))]
        exact ⟨mem.1, mem.2.le.trans (r.u.width.trans
          (mul_le_mul_of_nonneg_right le r.u.band.pos.le))⟩
      simp [Set.indicator, outside _ _ _ mem]
    _ = _ := by
      rw [setIntegral_Lam measurableSet_Ioi, ← Real.range_exp,
        ← Set.image_univ, integral_image_eq_integral_abs_deriv_smul
          MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
          Real.exp_injective.injOn, setIntegral_univ, score, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [smul_eq_mul, abs_of_pos (Real.exp_pos _), price, hit, Plan.apply, Slot.test]
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (Ink.p_pos _)]
      have a (w : ℝ) :
          exp (-w/2) * exp (-(x-w)/2) * exp (-x/2) = exp x / exp x^2 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_sub]
        congr 1; ring
      linear_combination -log v.p * r.u.part r.u.color (exp x) *
        (r.L.part r.s (r.want v j) (exp x / v.p ^ j)) * a (j * log v.p)

lemma hit_bound (w : ℝ) (J : Finset ℕ+) : ∑ j ∈ J, r.hit v j w ≤ r.old := by
  simp only [hit, Plan.part]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h : ∃ j ∈ J, w / (v.p:ℝ) ^ (j:ℕ) ∈ (r.L t).band.range
  swap
  · push Not at h
    rw [Finset.sum_eq_zero (fun j hj => by simp [Slot.part, h j hj])]
    exact Nat.zero_le _
  obtain ⟨j, hj, m⟩ := h
  have hp : (2 : ℝ) ≤ v.p := by exact_mod_cast v.p.2.two_le
  have neq (i k : ℕ)
      (hi : w / (v.p:ℝ)^i ∈ (r.L t).band.range)
      (hk : w / (v.p:ℝ)^k ∈ (r.L t).band.range) (lt : i < k) : False := by
    have pow (n : ℕ) := pow_pos (Ink.p_pos v.p) n
    apply ((lt_div_iff₀ (pow k)).mp hk.1).not_ge
    calc
      w ≤ (r.L t).band.b * v.p ^ i := ((div_lt_iff₀ (pow i)).mp hi.2).le
      _ ≤ (2 * (r.L t).band.a) * v.p ^ i :=
        mul_le_mul_of_nonneg_right (r.L t).width (pow i).le
      _ ≤ _ := by
        rw [mul_comm 2, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (r.L t).band.pos.le
        refine (mul_le_mul_of_nonneg_right hp (pow i).le).trans ?_
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by linarith) lt
  rw [Finset.sum_eq_single_of_mem j hj]
  · unfold Slot.part; split <;> omega
  intro i _ ij
  rw [Slot.part, _root_.ite_eq_right]
  rintro ⟨_, hm⟩
  exact (lt_or_gt_of_ne ij).elim (neq _ _ hm m) (neq _ _ m hm)

lemma integrable (j : ℕ+) :
    Integrable (fun q => r.price v j (horizontal e q)) (r.shell v.p e).μ := by
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    (log v.p * (r.u.m * (r.old:ℝ))) ?_
  refine .of_forall fun q => ?_
  have lp := (Ink.logp_pos v.p).le
  rw [price, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  · unfold Slot.part; split <;> simp
  · simpa using r.hit_bound v (horizontal e q) {j}

end

lemma corr_zero {j} (h : ¬ r.Meets j) :
    pCorr K j (r.L.test r.s) r.u.test = 0 := by
  refine pCorr_zero fun _ _ _ hx => ?_
  obtain ⟨t, m, _, xm⟩ := Plan.loc hx
  by_contra hy
  exact h ⟨t, m, _, xm, (r.u.loc hy).2⟩

variable {p : Nat.Primes}

def point (v : FPlace K) :=
  ∑ j ∈ r.u.powers, r.score v j

lemma corr_clean (hp : p ∈ clean K) (j : ℕ+) :
    dg K * pCorr K (p, j) (r.L.test r.s) r.u.test =
      ∑ v : AbovePrime K p, wf v.val * r.score v.val j := by
  rw [pCorr, corr_def, frobLaw_places, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [frobDist_unram _ (hp _ (place_above v)), zpow_natCast, Law.expect_point,
    IsGalois.card_aut_eq_finrank, Finset.sum_eq_single (r.want v.val j)]
  · rw [score, place_above v]
    have eq : (FPlace.frobOver ℚ v.val)^j.val * r.want v.val j = r.u.color :=
      mul_inv_cancel_left ..
    rw [eq]
    conv_rhs =>
      rw [← integral_add_right_eq_self _ (j * log p)]
      simp only [add_sub_cancel_right]
    change dg K * (primeWeight (p, j) * (wf v.val * ((dg K)⁻¹ * _))) =
      wf v.val * (primeWeight (p, j) *
        ∫ x, r.L.test r.s (r.want v.val j) x * r.u.test r.u.color (x+primeTime (p, j)))
    have : 0 < dg K := dg_pos
    field_simp
  · intro g _ ne
    apply integral_eq_zero_of_ae
    refine .of_forall fun x => mul_eq_zero_of_right _ ?_
    by_contra nz
    apply ne; rw [want, ← (r.u.loc nz).1, inv_mul_cancel_left]
  · simp

def gain (p : Nat.Primes) := ∑ v : AbovePrime K p, wf v.val * r.point v.val

lemma gain_total :
    ∑ p ∈ r.pool, r.gain p = dg K * pSum K (cut K) (r.L.test r.s) r.u.test := by
  rw [pSum, tsum_subtype _ (fun j => pCorr K j (r.L.test r.s) r.u.test),
    tsum_eq_sum (s := r.pool ×ˢ r.u.powers), Finset.sum_product, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p m => ?_
    have hp := ((r.mem_pool).mp m).1
    simp only [gain, point, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Set.indicator_of_mem (show (p, j) ∈ cut K from hp), corr_clean r hp]
  · rintro ⟨p, j⟩ out
    by_cases m : (p, j) ∈ cut K
    swap; · exact Set.indicator_of_notMem m _
    rw [Set.indicator_of_mem m]
    apply corr_zero
    intro meets
    exact out (Finset.mem_product.mpr ⟨r.mem_pool.mpr ⟨m, _, meets⟩, meets.power⟩)

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands
