module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Wave

@[expose] public section
noncomputable section

/-!
Numerical schedule for telescoping the dyadic upgrade comparison.

Two regimes:
* low steps, from arbitrarily close to surcharge 0; no markers,
  can compare slot v bits with target m v bits, pay descent at larger surcharge.
* high steps; markers pay for extra width at the *increment* in surcharge,
  even in the last step where the surcharge is kicked through the roof.
  Compare slot v bits with target m·(v+b) bits.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open Real

def slack (C : ℕ) (N : ℝ) : ℕ :=
  ⌈4 + 2*C*log N⌉₊

lemma log_two_bounds : 0.5 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1; norm_num
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma slack_width (C : ℕ) {N : ℝ} (h : 0 < N) {p : ℝ} (hp : 2 ≤ p) :
    4 * N ^ C ≤ p ^ slack C N := by
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_pow, log_pow]
  have lo := log_le_log (by norm_num) hp
  have four : log 4 = (2 : ℕ) * log 2 := by rw [← log_pow]; norm_num
  push_cast at four
  have ceil : 4 + 2*C*log N ≤ slack C N := Nat.le_ceil _
  linarith only [four, log_two_bounds.2, ceil, mul_le_mul_of_nonneg_left
    (log_two_bounds.1.trans lo) (Nat.cast_nonneg (slack C N))]

structure Schedule where
  w : Wave
  S : Surface
  C : ℕ
  R : ℝ
  rig : Rig S C R
  m : ℕ
  power : ∃ k : ℕ, m = 2^k

namespace Schedule
variable (p : Schedule)

lemma pos : 0 < p.m := by
  obtain ⟨k,e⟩ := p.power
  rw [e]; positivity

lemma one_m : 1 ≤ (p.m : ℝ) := by exact_mod_cast p.pos
lemma big : 10000 ≤ (p.C : ℝ) := by exact_mod_cast p.rig.big
lemma span : 1 ≤ p.R + p.w.L := by linarith [p.rig.grain,p.w.one]

def P := 8 * (p.C : ℝ)^2
def W := 5 * p.P * (p.R + p.w.L)
def wage := 22 * p.P * p.W * p.S.d * p.m

lemma P_big : 10000 ≤ p.P := by
  calc
    _ ≤ 8 * (10000 : ℝ)^2 := by norm_num
    _ ≤ _ := by unfold P; gcongr; exact p.big

lemma P_pos : 0 < p.P := by linarith [p.P_big]

lemma P_le : p.P ≤ p.W :=
  (le_mul_of_one_le_left p.P_pos.le (show (1:ℝ) ≤ 5 by norm_num)).trans
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) p.P_pos.le) p.span)

lemma W_pos : 0 < p.W := p.P_pos.trans_le p.P_le
lemma wage_pos : 0 < p.wage :=
  mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) p.P_pos) p.W_pos) p.S.pos)
    (Nat.cast_pos.mpr p.pos)

def r (z : ℕ) : ℕ := p.C * z * 8
def Q (z : ℕ) : ℝ := 2^(p.r z)
def δ (z) := 1 / p.Q z
def N (z) := p.Q z * exp (10000 + p.R + p.w.L)
def b (z) := slack p.C (p.N z)

lemma earn (z) : (p.C : ℝ) * p.r z = p.P * z := by
  unfold r P
  push_cast
  ring

lemma rp {z} (hz : 0 < z) : 0 < p.r z := by
  have hp := p.rig.big
  have : 0 < p.C := by omega
  unfold r; positivity

lemma Q_big {z : ℕ} (hz : 0 < z) : 2 * p.C * exp (16*z) * (z : ℝ)^2 ≤ p.Q z := by
  have zo : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  have e (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]
  calc
    _ ≤ exp (2*p.C) * exp (16*z) * exp z ^ 2 := by gcongr <;> apply e
    _ ≤ _ := by
      rw [← exp_add,← exp_nat_mul,← exp_add,Q,
        ← log_le_log_iff (by positivity) (by positivity), log_exp, log_pow,r]
      push_cast
      have lo := mul_le_mul_of_nonneg_left log_two_bounds.1 (show 0 ≤ p.C * (z:ℝ) by positivity)
      linarith only [lo, le_mul_of_one_le_right (Nat.cast_nonneg p.C) zo,
        mul_le_mul_of_nonneg_right p.big (Nat.cast_nonneg z)]

lemma Q_pos (z) : 0 < p.Q z := by unfold Q; positivity
lemma Q_one (z) : 1 ≤ p.Q z := one_le_pow₀ (by norm_num)

lemma fine {z} (hz : 0 < z) : p.C ≤ p.Q z := by
  calc
    _ ≤ 2 * p.C * (1:ℝ) * 1 := by linarith [p.big]
    _ ≤ _ := le_trans (by
      gcongr
      · exact one_le_exp (by positivity)
      · exact one_le_pow₀ (by exact_mod_cast hz)) (p.Q_big hz)

lemma δ_pos (z) : 0 < p.δ z := one_div_pos.mpr (p.Q_pos z)
lemma δ_one (z) : p.δ z ≤ 1 := div_le_self (by norm_num) (p.Q_one z)

lemma precision (z) : p.Q z ≤ p.N z :=
  le_mul_of_one_le_right (p.Q_pos z).le (one_le_exp (by linarith [p.span]))
lemma N_pos (z) : 0 < p.N z := (p.Q_pos z).trans_le (p.precision z)

lemma base (z) : 10000 * exp p.R ≤ p.N z := by
  calc
    _ ≤ exp 10000 * exp p.R := by gcongr; linarith [add_one_le_exp 10000]
    _ ≤ 1 * exp (10000 + p.R + p.w.L) := by
      rw [← exp_add,one_mul,exp_le_exp]; linarith [p.w.one]
    _ ≤ _ := by unfold N; gcongr; exact p.Q_one _

lemma room (z) : (0 + 1/p.N z) * 3 < p.δ z / exp p.w.L := by
  rw [N,exp_add,δ]
  have q := p.Q_pos z
  field_simp
  linarith [add_one_le_exp (10000 + p.R),p.rig.grain]

lemma width (z) : 4 * p.N z ^ p.C ≤ 2 ^ p.b z :=
  slack_width _ (p.N_pos z) le_rfl

lemma slack_bound {z} (hz : 0 < z) : (p.b z : ℝ) + p.r z ≤ p.W * z := by
  have cz : 10000 ≤ (p.C:ℝ) * z :=
    p.big.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hz))
  let J := p.R + p.w.L
  have J1 : 1 ≤ J := p.span
  have jm : (p.C:ℝ)*z ≤ p.C*z*J := le_mul_of_one_le_right (by positivity) J1
  have lg : log (p.N z) ≤ 10 * (p.C*z*J) := by
    rw [N,log_mul (p.Q_pos _).ne' (exp_pos _).ne',Q,log_pow,r,log_exp]
    rw [add_assoc]
    push_cast
    linarith only [jm, cz, show J ≤ p.C*z*J from le_mul_of_one_le_left
      (by linarith) (by linarith), mul_le_mul_of_nonneg_left log_two_bounds.2
      (show 0 ≤ (p.C:ℝ)*z by positivity)]
  have lg0 := log_nonneg ((p.Q_one z).trans (p.precision z))
  have size : (p.b z : ℝ) ≤ 4 + 2*p.C*log (p.N z) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have boost : (p.C:ℝ)*z*J ≤ p.C*(p.C*z*J) :=
    le_mul_of_one_le_left (by linarith) (by linarith [p.big])
  rw [W,P,r]
  push_cast
  linarith only [boost, size, jm, cz, mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg p.C)]

/-- A step upgrades surcharge s → t. Target m·(v+o) bits; slot v bits.
`z` indexes scale; cost O(1/z) summable over dyadic z. -/
structure Step (z v o n : ℕ) (s t : ℝ) : Prop where
  scale : 0 < z
  wide : 0 < v
  gap : 2*s ≤ t
  regime :
    (s = p.P / (4*(z:ℝ)^2) ∧ t = p.P/(z:ℝ)^2 ∧ o = 0 ∧ n = 0) ∨
    (s = p.P*z ∧ t ≤ p.P*exp (16*z) ∧ o = p.b z ∧ n = p.m * p.b z + p.r z ∧
     z^3 ≤ p.m ∧ p.C * p.r z ≤ v)

namespace Step
variable {p} {z v o n : ℕ} {s t : ℝ} (h : p.Step z v o n s t)
include h

lemma one : 1 ≤ (z:ℝ) := by exact_mod_cast h.scale

lemma offset : o ≤ p.b z := by rcases h.regime with ⟨_,_,rfl,_⟩|⟨_,_,rfl,_⟩ <;> omega

lemma limit : n ≤ p.m * p.b z + p.r z := by
  rcases h.regime with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl,_⟩ <;> omega

lemma earn (hn : 0 < n) : p.C * p.r z ≤ v ∧ p.C * p.r z ≤ s := by
  rcases h.regime with ⟨_,_,_,rfl⟩|⟨rfl,_,_,_,_,cash⟩
  · omega
  exact ⟨cash,(p.earn _).le⟩

lemma lower : p.P / (4*(z:ℝ)^2) ≤ s := by
  rcases h.regime with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact le_rfl
  exact le_trans (div_le_self p.P_pos.le (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ h.one))) (le_mul_of_one_le_right p.P_pos.le h.one)

lemma upper : t ≤ p.P*exp (16*z) := by
  rcases h.regime with ⟨_,rfl,_⟩|⟨_,hi,_⟩
  · exact le_trans (div_le_self p.P_pos.le (one_le_pow₀ h.one))
      (le_mul_of_one_le_right p.P_pos.le (one_le_exp (by positivity)))
  exact hi

lemma nonneg : 0 ≤ s := le_trans (div_nonneg p.P_pos.le (by positivity)) h.lower
lemma le : s ≤ t := by linarith [h.nonneg,h.gap]

lemma scale_gap : 24 * p.δ z ≤ s / 2 := by
  have z2 : (z:ℝ)^2 ≤ p.Q z := le_trans
    (le_mul_of_one_le_left (by positivity) <|
      one_le_mul_of_one_le_of_one_le (by linarith [p.big]) (one_le_exp (by positivity)))
    (p.Q_big h.scale)
  have q := p.Q_pos z
  have zp := h.scale
  apply le_trans _ (div_le_div_of_nonneg_right h.lower (by norm_num))
  rw [δ]
  field_simp
  linarith only [mul_le_mul z2 (show 192 ≤ p.P by linarith [p.P_big]) (by norm_num) q.le]

lemma fine : p.C * (5+t) * p.δ z * (z:ℝ)^2 ≤ p.P := by
  have a : 5 ≤ p.P * exp (16*z) :=
    le_trans (by linarith [p.P_big]) (le_mul_of_one_le_right p.P_pos.le (one_le_exp (by positivity)))
  have tot : 5+t ≤ 2 * p.P * exp (16*z) := by linarith only [h.upper,a]
  have q := p.Q_pos z
  rw [δ]
  field_simp
  linear_combination
    (p.C * (z:ℝ)^2) * tot + mul_le_mul_of_nonneg_left (p.Q_big h.scale) p.P_pos.le

lemma bulk : p.m * p.b z + (p.r z : ℝ) ≤ p.m * (p.W * z) := by
  linear_combination
    (p.m:ℝ) * p.slack_bound h.scale + (p.r z:ℝ) * p.one_m

/-- Marker cancellation vs radix digits, without log 2 factor. -/
lemma cancellation :
    t * (p.r z + p.m * ((p.b z : ℝ)-o)) +
      (t-s) * (p.m * (o:ℝ) - n) ≤ p.P * p.W * p.m / z := by
  have P := p.P_pos
  have W := p.W_pos
  have zp := h.scale
  rcases h.regime with ⟨_,rfl,rfl,rfl⟩|⟨rfl,_,rfl,rfl,small,_⟩
  · simp only [Nat.cast_zero,mul_zero,sub_zero,add_zero]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linear_combination (p.P * z) * h.bulk
  · apply (le_div_iff₀ (by positivity)).mpr
    push_cast
    have e : (p.r z : ℝ) ≤ p.W * z := le_trans (le_add_of_nonneg_left (by positivity)) (p.slack_bound zp)
    have low : (z:ℝ)^3 ≤ p.m := by exact_mod_cast small
    linear_combination (p.P * (z:ℝ)^2) * e + (p.P * p.W) * low

private lemma small {x y : ℝ} (hx : x ≤ p.S.d * (p.m * (p.W * z)))
    (xp : 0 ≤ x) (hy : y ≤ p.C * (5+t)) :
    x * y * p.δ z ≤ p.P * p.W * p.S.d * p.m / z := by
  have d := p.S.pos
  have W := p.W_pos
  have kp : 0 ≤ p.C * (5+t) := mul_nonneg (by positivity)
    (add_nonneg (by norm_num) (h.nonneg.trans h.le))
  apply (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hy xp).trans
    (mul_le_mul_of_nonneg_right hx kp)) (p.δ_pos z).le).trans
  apply (le_div_iff₀ (Nat.cast_pos.mpr h.scale)).mpr
  linear_combination (p.S.d * p.m * p.W) * h.fine

lemma error {V U radix : ℝ} (f : V ≤ 4)
    (ideal : U ≤ p.S.d * (p.m * (o:ℝ) - n) * log 2 + 8 * p.m * p.δ z)
    (digits : radix ≤ (p.r z + p.m * ((p.b z:ℝ)-o)) * log 2 + 11 * p.δ z) :
    p.C * (p.m + p.S.d * n) * (1 + (V+t)) / p.Q z +
      t * p.S.d * radix + (t-s) * U ≤ p.wage / z := by
  have d := p.S.pos
  have W := p.W_pos
  have P := p.P_pos
  have st := sub_nonneg.mpr h.le
  have tp := h.nonneg.trans h.le
  have log0 : 0 ≤ log 2 := by positivity
  have marker := (mul_le_mul_of_nonneg_left h.cancellation log0).trans
    (mul_le_of_le_one_left (by positivity) log_two_bounds.2)
  have vol : 1 ≤ p.W*z := one_le_mul_of_one_le_of_one_le
    (by linarith [p.P_big,p.P_le]) h.one
  have deg : p.S.d ≤ p.S.d * (p.m * (p.W * z)) :=
    le_mul_of_one_le_right d.le (one_le_mul_of_one_le_of_one_le p.one_m vol)
  have mul : (p.m:ℝ) ≤ p.S.d * (p.m * (p.W * z)) :=
    (le_mul_of_one_le_right (by positivity) vol).trans
      (le_mul_of_one_le_left (by positivity) p.S.one_le_d)
  have count : p.S.d * n ≤ p.S.d * (p.m * (p.W * z)) :=
    mul_le_mul_of_nonneg_left (le_trans (by exact_mod_cast h.limit) h.bulk) d.le
  have charge : p.C * (1 + (V+t)) ≤ p.C * (5+t) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k : t ≤ p.C * (5+t) := le_trans (by linarith : t ≤ 5+t)
    (le_mul_of_one_le_left (by linarith) (by linarith [p.big]))
  have l : t-s ≤ p.C*(5+t) := (sub_le_self _ h.nonneg).trans k
  have u := h.small mul (by positivity) charge
  have u' := h.small count (by positivity) charge
  have g := h.small deg (by positivity) k
  have w := h.small mul (by positivity) l
  unfold wage
  rw [div_eq_mul_one_div,← δ]
  linear_combination (t*p.S.d) * digits + (t-s) * ideal + p.S.d * marker +
    u + u' + 11*g + 8*w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Schedule.Step
