module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Charge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Length

/-!
# The ridge rider's environment

Hypotheses per index in the proof of the ridge averaging `Bound`.
`ints` is supplied for all large `q` by `eventually_integrated`.
The rest are period and cutoff conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Real (log exp)

structure Stage where
  (d C H : ℝ)
  hd : 1 ≤ d
  hC : 1 ≤ C
  hH : 1 ≤ H
  S : Model d C
  (a b ℓ : ℝ)
  ha : 0 < a
  hab : a < b
  len : ℓ = log (b/a)
  (M R I s : ℝ)
  hM : 1 ≤ M
  hR : 1 ≤ R
  hI : 1 ≤ I
  sh : 100 ≤ s
  sRI : 2*a*R*I ≤ s
  (J q N : ℕ)
  hJ : 0 < J
  hq : 0 < q
  hN : 0 < N
  Wle : log N ≤ I*q
  dvd : 2^q ∣ N
  δ : ℝ
  step : δ * J = log 2
  short : ℓ + δ ≤ log 2
  small : δ ≤ ℓ/100
  precision : (200*I + 2*s)*δ ≤ 1
  overhead : 10*s*d*(1 + log J) ≤ q
  tail : s*d*I ≤ 2 ^ J
  ints (r : Room) : r.d = d → r.C = C → r.h = 2*r.l →
    ∀ {c}, |c| ≤ 3 → r.J q c 0.60 N s ≤ 400*H*q

namespace Stage


variable (p : Stage)

def t : ℝ := p.ℓ + p.δ

def g : ℝ := p.a * (1/p.a - 1/p.b)

theorem d0 : 0 < p.d := zero_lt_one.trans_le p.hd
theorem H0 : 0 < p.H := zero_lt_one.trans_le p.hH
theorem M0 : 0 < p.M := zero_lt_one.trans_le p.hM
theorem R0 : 0 < p.R := zero_lt_one.trans_le p.hR
theorem I0 : 0 < p.I := zero_lt_one.trans_le p.hI
theorem s0 : 0 < p.s := by linarith [p.sh]
theorem hb : 0 < p.b := p.ha.trans p.hab
theorem J0 : 0 < (p.J : ℝ) := Nat.cast_pos.mpr p.hJ
theorem q0 : 0 < (p.q : ℝ) := Nat.cast_pos.mpr p.hq
theorem q1 : (1:ℝ) ≤ p.q := Nat.one_le_cast.mpr p.hq
theorem W0 : 0 ≤ log p.N := log_side p.hN

theorem δ0 : 0 < p.δ :=
  pos_of_mul_pos_left (by rw [p.step]; exact Real.log_pos (by norm_num)) p.J0.le

theorem ℓ0 : 0 < p.ℓ := by linarith [p.small, p.δ0]

theorem t0 : 0 < p.t := add_pos p.ℓ0 p.δ0

theorem t_hi : p.t < 0.70 := p.short.trans_lt log2_hi

theorem t_log : p.t ≤ log ((2:ℕ) : ℝ) := by norm_num; exact p.short

theorem ℓ_hi : p.ℓ < 1 := by linarith [p.short, p.δ0, log2_hi]

theorem s_prec : p.s*p.δ ≤ 1 := le_trans
  (mul_le_mul_of_nonneg_right (by linarith [p.I0, p.s0]) p.δ0.le) p.precision


theorem sd_log : 10*p.s*p.d*log p.J ≤ p.q :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith)
    (by have := p.s0; have := p.d0; positivity)) p.overhead

theorem sd_le : p.s*p.d ≤ p.q := by
  have := p.s0
  have := p.d0
  calc
    _ ≤ 10*(p.s*p.d) := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_trans (le_mul_of_one_le_right (by positivity)
        (by linarith [log_side p.hJ])) p.overhead

theorem g_lower : p.ℓ/2 ≤ p.g := by
  have := p.ha
  have := p.hb
  have hp : p.g = 1 - p.a/p.b := by unfold g; field_simp
  have hx : exp p.ℓ = p.b/p.a := by rw [p.len, Real.exp_log (by positivity)]
  have bar : exp p.ℓ ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    linarith [p.short, p.δ0]
  have en : exp p.ℓ * p.g = exp p.ℓ - 1 := by rw [hp, hx]; field_simp
  apply le_of_mul_le_mul_left _ (Real.exp_pos p.ℓ)
  rw [en]
  have := p.ℓ0
  linear_combination (p.ℓ/2)*bar + Real.add_one_le_exp p.ℓ

theorem g0 : 0 < p.g := (half_pos p.ℓ0).trans_le p.g_lower

/-- Sector boundary. -/
def z : ℕ → ℝ := slope p.M p.J

theorem z0 (i) : 0 < p.z i := slope_pos p.hM _ _

theorem z_strict : StrictMono p.z := slope_strictMono p.hM p.hJ


theorem alpha_eq (j) : alpha p.J j = exp (p.δ*j) := by
  have := p.J0
  unfold alpha
  rw [← p.step]; field_simp

theorem z_eq (i) : p.z i = p.M * exp (p.δ*i) := by rw [z, slope, p.alpha_eq]

theorem z_zero : p.z 0 = p.M := by simp [p.z_eq]

theorem z_step (i) : p.z (i+1) = p.z i * exp p.δ := by
  rw [p.z_eq, p.z_eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    Real.exp_add, ← mul_assoc]

theorem z_double (i) : p.z (i+p.J) = 2*p.z i := by
  rw [p.z_eq, p.z_eq, Nat.cast_add, mul_add, p.step, Real.exp_add,
    Real.exp_log (by norm_num)]
  ring

theorem z_end : p.z (p.J^2) = p.M * 2^p.J := by
  rw [p.z_eq, Nat.cast_pow, sq, ← mul_assoc, p.step, mul_comm (log 2),
    Real.exp_nat_mul, Real.exp_log (by norm_num)]

def weight (i k : ℕ) := aperture (p.z i) (p.z k)

theorem weight_pos {i k} (h : i < k) : 0 < p.weight i k :=
  aperture_pos (p.z0 i) (p.z_strict h)

theorem weight_add (i k l) : p.weight i k + p.weight k l = p.weight i l :=
  aperture_add _ _ _

/-- Charge normalization at a block starting at `base`. -/
def u (base : ℕ) : ℝ := p.a / p.q / p.z base

theorem u_pos (base) : 0 < p.u base := div_pos (div_pos p.ha p.q0) (p.z0 base)

theorem z_mul_u (base) : p.z base * p.u base = p.a / p.q :=
  mul_div_cancel₀ _ (p.z0 base).ne'


def room (base : ℕ) {i k : ℕ} (h : i < k) : Room where
  d := p.d
  C := p.C
  hd := p.hd
  hC := p.hC
  S := p.S
  l := p.z i
  h := p.z k
  u := p.u base
  hl := one_le_slope p.hM _ _
  hh := p.z_strict h
  hu := p.u_pos _

/-- Ridge price for a band. -/
def price (base : ℕ) {i k : ℕ} (h : i < k) (x : ℝ) : ℝ :=
  (p.room base h).B p.q x (x+p.t) p.N p.s

theorem tx (x : ℝ) : x < x+p.t := lt_add_of_pos_right _ p.t0

theorem tx_log (x : ℝ) : x+p.t-x ≤ log ((2:ℕ):ℝ) := by
  rw [add_sub_cancel_left]; exact p.t_log

theorem price_nonneg (base) {i k} (h : i < k) (x : ℝ) :
    0 ≤ p.price base h x :=
  (p.room base h).B_nonneg p.hq (p.tx x) p.hN (.inl rfl) (p.tx_log _) p.dvd p.s0.le

theorem block (base : ℕ) : base < base + p.J := Nat.lt_add_of_pos_right p.hJ

end Stage

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
