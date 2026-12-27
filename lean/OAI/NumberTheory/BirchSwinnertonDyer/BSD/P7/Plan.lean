module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Radix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Speed.Speed


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open NumberField
open Filter Topology Arch

lemma Radix.one_lt_real (p : Radix) : 1 < (p.q : ℝ) := by exact_mod_cast p.one_lt_q

lemma Radix.log_pos (p : Radix) : 0 < Real.log p.q := Real.log_pos p.one_lt_real

/-- Parameters, scales, and digit allocations. -/
structure Plan extends Radix where
  r : ℕ
  u : ℕ
  r_pos : 0 < r
  u_pos : 0 < u
  loss : ℕ
  star : InfinitePlace E
  α : InfinitePlace E → ℝ
  α_nonneg : ∀ j, 0 ≤ α j
  a : ℝ
  θ : ℝ
  σ : ℝ
  a_pos : 0 < a
  a_lt : a < 1
  θ_pos : 0 < θ
  θ_le : θ ≤ 1
  σ_pos : 0 < σ
  σ_lt : σ < 1

  X : ℕ → ℝ
  B : ℕ → ℝ
  R : ℕ → ℝ
  X_ge : ∀ n, toRadix.q ≤ X n
  X_tendsto : Tendsto X atTop atTop
  B_ge : ∀ n, 2 ≤ B n
  slow : Tendsto (fun n => Real.log (B n) / Real.log (X n)) atTop (𝓝 0)
  score_le' : ∀ n, Real.log (X n) / Real.log toRadix.q ≤ B n
  R_ge : ∀ n, 1 ≤ R n
  R_tendsto : Tendsto R atTop atTop
  R_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ n, R n ≤ C * X n ^ a

  e : ℕ → Fin u → ℕ
  e_le' : ∀ n i, e n i ≤ ⌊σ * (Real.log (X n) / Real.log toRadix.q)⌋₊
  margin : ℝ
  margin_pos : 0 < margin
  budget' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (r * (∑ j, j.mult * (a * α j + θ)) + margin - ε) *
      (Real.log (X n) / Real.log toRadix.q) ≤ ∑ i, (e n i : ℝ)

namespace Plan

variable (p : Plan)

/-- Number of source sides. -/
def N := p.r + p.u

instance : NeZero p.r := ⟨p.r_pos.ne'⟩
instance : NeZero p.u := ⟨p.u_pos.ne'⟩
instance : NeZero p.N := ⟨by unfold N; have := p.r_pos; omega⟩

/-- Extra size exponent at a place. -/
def κ (j) := p.a * p.α j + p.θ

/-- Total extra size exponent. -/
def kappa := ∑ j : InfinitePlace p.E, j.mult * p.κ j

/-- Multiplicity at the chosen place. -/
def d : ℝ := p.star.mult

/-- Exponent for mesh and translation precision. -/
def K := 8 + Finset.univ.sup' Finset.univ_nonempty p.α

variable (n : ℕ)

/-- Logarithmic scale and normalizer. -/
def score := Real.log (p.X n) / Real.log p.q

/-- Width of hidden word. -/
def b := ⌊p.σ * p.score n⌋₊

/-- Low width for near sink high-word tests. -/
def low := p.b n + ⌊p.kappa * p.score n⌋₊

/-- Width for translations; also of inactive suffix. -/
def s := ⌊(deg p.E * p.K) * p.score n⌋₊

/-- Main precision. -/
def M := p.b n + p.s n

/-- Low width in a response split. -/
def tail (i) := p.b n - p.e n i

/-- Omitted digits in the refined ideal reading. -/
def short := p.b n - p.loss

/-- Digits added in the refinement. -/
def trim := min p.loss (p.b n)

/-- Count F₀ for spreading missing weight. -/
def free := p.r * p.low n + ∑ i, p.tail n i

/-- Error tolerance in near diagram. -/
def nearErr := (p.B n)⁻¹

/-- Error tolerance in far diagram. -/
def farErr := p.B n ^ 2 * Real.sqrt (p.R n / p.X n)

/-- Velocity bound in the chosen units. -/
def vel := Real.sqrt (p.X n / p.R n) / (p.score n * p.B n ^ 3)

/-- Matrix bound for shear. -/
def sh := p.B n ^ (11 * p.u)

/-- Transport overhead for a row's digits. -/
def fee (i : Fin p.u) : ℝ := (p.q : ℝ) ^ ((p.e n i : ℝ) / p.d)

lemma one_lt_X : 1 < p.X n := p.one_lt_real.trans_le (p.X_ge n)

lemma log_X_pos : 0 < Real.log (p.X n) := Real.log_pos (p.one_lt_X n)

lemma score_mul : p.score n * Real.log p.q = Real.log (p.X n) :=
  div_mul_cancel₀ _ p.log_pos.ne'

lemma score_le : p.score n ≤ p.B n := p.score_le' n

lemma score_ge : 1 ≤ p.score n := by
  exact (one_le_div p.log_pos).mpr
    (Real.log_le_log (zero_lt_one.trans p.one_lt_real) (p.X_ge n))

lemma score_pos : 0 < p.score n := zero_lt_one.trans_le (p.score_ge n)

lemma X_pos : 0 < p.X n := zero_lt_one.trans (p.one_lt_X n)

lemma one_le_X : 1 ≤ p.X n := (p.one_lt_X n).le

lemma log_le : Real.log (p.X n) ≤ Real.log p.q * p.B n := by
  rw [← score_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (p.score_le n) p.log_pos.le

lemma B_pos : 0 < p.B n := by linarith [p.B_ge n]

lemma one_le_B : 1 ≤ p.B n := by linarith [p.B_ge n]

lemma R_pos : 0 < p.R n := zero_lt_one.trans_le (p.R_ge n)

lemma κ_pos (j) : 0 < p.κ j :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg p.a_pos.le (p.α_nonneg _)) p.θ_pos

lemma kappa_pos : 0 < p.kappa :=
  Finset.sum_pos (fun j _ => mul_pos
    (Nat.cast_pos.mpr j.mult_pos) (p.κ_pos j)) Finset.univ_nonempty

lemma d_ge : 1 ≤ p.d := by
  unfold d
  exact_mod_cast p.star.mult_pos

lemma K_bound (j) : 8 + p.α j ≤ p.K := by
  unfold K
  gcongr
  exact Finset.le_sup' p.α (Finset.mem_univ _)

lemma K_ge : 8 ≤ p.K := by linarith [p.K_bound p.star, p.α_nonneg p.star]

lemma b_bound : p.b n ≤ p.σ * p.score n :=
  Nat.floor_le (mul_nonneg p.σ_pos.le (p.score_pos n).le)

lemma low_bound : p.low n ≤ (p.b n : ℝ) + p.kappa * p.score n := by
  rw [low, Nat.cast_add]
  gcongr
  exact Nat.floor_le (mul_nonneg p.kappa_pos.le (p.score_pos n).le)

lemma M_bound : p.M n ≤ (p.σ + deg p.E * p.K) * p.score n := by
  rw [M, Nat.cast_add, add_mul]
  exact add_le_add (p.b_bound n) (Nat.floor_le (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (by linarith [p.K_ge])) (p.score_pos n).le))

lemma fee_ge (i) : 1 ≤ p.fee n i := by
  exact Real.one_le_rpow p.one_lt_real.le
    (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans p.d_ge))

lemma fee_le (i) : p.fee n i ≤ (p.q : ℝ) ^ p.b n := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le p.one_lt_real.le
  exact (div_le_self (Nat.cast_nonneg _) p.d_ge).trans
    (Nat.cast_le.mpr (p.e_le' n i))

lemma pow_b_le : (p.q : ℝ) ^ p.b n ≤ p.X n := by
  rw [← Real.log_le_log_iff (pow_pos (zero_lt_one.trans p.one_lt_real) _) (p.X_pos n),
    Real.log_pow, ← score_mul]
  exact mul_le_mul_of_nonneg_right ((p.b_bound n).trans
    (mul_le_of_le_one_left (p.score_pos n).le p.σ_lt.le)) p.log_pos.le

lemma b_le_low : p.b n ≤ p.low n := Nat.le_add_right ..

lemma low_le_s : p.low n ≤ p.s n := by
  have hk : p.kappa ≤ deg p.E * (p.K - 1) := by
    rw [deg, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    gcongr
    unfold κ
    nlinarith [p.a_lt, p.α_nonneg j, p.K_bound j, p.θ_le]
  have hs : p.σ + p.kappa ≤ deg p.E * p.K := by
    have : (1 : ℝ) ≤ deg p.E := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=p.E)
    linarith [p.σ_lt]
  apply Nat.le_floor
  refine (p.low_bound n).trans ((add_le_add (p.b_bound n) le_rfl).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hs (p.score_pos n).le

lemma s_le_M : p.s n ≤ p.M n := Nat.le_add_left ..

lemma low_le_M : p.low n ≤ p.M n := (p.low_le_s n).trans (p.s_le_M n)

lemma b_le_M : p.b n ≤ p.M n := Nat.le_add_right ..

lemma e_le (i) : p.e n i ≤ p.b n := p.e_le' n i

lemma tail_add (i) : p.tail n i + p.e n i = p.b n := Nat.sub_add_cancel (p.e_le n i)

lemma short_add : p.short n + p.trim n = p.b n := by unfold short trim; omega

lemma b_le_free : p.b n ≤ p.free n := by
  refine (p.b_le_low n).trans ?_
  unfold free
  exact (Nat.le_mul_of_pos_left _ p.r_pos).trans (Nat.le_add_right ..)

lemma budget (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
    (p.r * p.kappa + p.margin - ε) * p.score n ≤ ∑ i, (p.e n i : ℝ) :=
  p.budget' ε hε

lemma score_tendsto : Tendsto p.score atTop atTop :=
  (Real.tendsto_log_atTop.comp p.X_tendsto).atTop_div_const p.log_pos

lemma B_tendsto : Tendsto p.B atTop atTop := tendsto_atTop_mono p.score_le p.score_tendsto

lemma b_tendsto : Tendsto p.b atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (p.score_tendsto.const_mul_atTop p.σ_pos)

lemma b_score : Tendsto (fun n => p.b n / p.score n) atTop (𝓝 p.σ) :=
  (tendsto_nat_floor_mul_div_atTop p.σ_pos.le).comp p.score_tendsto

lemma short_score : Tendsto (fun n => p.short n / p.score n) atTop (𝓝 p.σ) := by
  have e := p.b_score.sub (p.score_tendsto.const_div_atTop p.loss)
  rw [sub_zero] at e
  refine e.congr' ?_
  filter_upwards [p.b_tendsto.eventually (eventually_ge_atTop p.loss)] with n hn
  rw [short, Nat.cast_sub hn, sub_div]

lemma free_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, p.free n ≤ (p.N - p.margin / p.σ + ε) * (p.b n : ℝ) := by
  let η := min p.margin (ε * p.σ)
  filter_upwards [p.budget η (lt_min p.margin_pos (mul_pos hε p.σ_pos))] with n hn
  have h : (p.free n : ℝ) ≤ p.N * (p.b n : ℝ) - (p.margin-η) * p.score n := by
    simp only [free, tail, N, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub (p.e_le n _),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (p.low_bound n) (Nat.cast_nonneg (α:=ℝ) p.r)]
  have b : (p.margin / p.σ - ε) * p.b n ≤ (p.margin-η) * p.score n := by
    calc
      _ ≤ ((p.margin-η) / p.σ) * p.b n := by
        rw [sub_div]
        gcongr
        exact (div_le_iff₀ p.σ_pos).mpr (min_le_right ..)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀' p.σ_pos).mpr (p.b_bound n))
          (sub_nonneg.mpr (min_le_left ..))
  linarith

lemma margin_bound : 1 ≤ p.N - p.margin / p.σ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,h,b⟩ := ((p.free_bound ε hε).and
    (p.b_tendsto.eventually (eventually_gt_atTop 0))).exists
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr b)
  rw [one_mul]
  exact le_trans (Nat.cast_le.mpr (p.b_le_free n)) h

/-- Bundling X, B for `monomial_speed`. -/
abbrev scale : Speed.Scale (atTop : Filter ℕ) := ⟨p.X, p.B, p.X_tendsto, p.B_tendsto, p.slow⟩

lemma nearErr_pos : 0 < p.nearErr n := inv_pos.mpr (p.B_pos n)

lemma farErr_pos : 0 < p.farErr n :=
  mul_pos (pow_pos (p.B_pos n) _)
    (Real.sqrt_pos.mpr (div_pos (p.R_pos n) (p.X_pos n)))

lemma vel_pos : 0 < p.vel n :=
  div_pos
    (Real.sqrt_pos.mpr (div_pos (p.X_pos n) (p.R_pos n)))
    (mul_pos (p.score_pos n) (pow_pos (p.B_pos n) _))

lemma nearErr_tendsto : Tendsto p.nearErr atTop (𝓝 0) := p.B_tendsto.inv_tendsto_atTop

lemma farErr_tendsto : Tendsto p.farErr atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := p.R_bound
  have H : Tendsto (fun n => p.B n ^ 2 * Real.sqrt (C * p.X n ^ p.a / p.X n)) atTop (𝓝 0) := by
    monomial_speed p.scale [p.a_lt]
  refine squeeze_zero (fun n => (p.farErr_pos n).le) (fun n => ?_) H
  have := p.X_pos n
  unfold farErr
  gcongr
  exact h n

lemma farErr_vel : p.farErr n * p.vel n = (p.score n * p.B n)⁻¹ := by
  rw [farErr, vel, show p.X n / p.R n = (p.R n / p.X n)⁻¹ by rw [inv_div],
    Real.sqrt_inv]
  have := p.B_pos n
  have := p.score_pos n
  have := Real.sqrt_pos.mpr (div_pos (p.R_pos n) (p.X_pos n))
  field_simp

end Plan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
