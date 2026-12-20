module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.ParamsLarge
import OAI.NumberTheory.HeckeWeil.Money

/-! Fine tuning search.

We use k fixed accuracy parameter (η=1/k); scalar errors in k are
sandwiched by small negative powers. n (large-compared-to-k) and T
(exponential-in-n) then have plenty of room. The hypotheses here
will be imposed for the finite estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open Real Filter

variable {g n k : ℕ} {j : Axis g → ℕ}

structure Fine (g k : ℕ) : Prop where
  big : exp 1e100 ≤ k
  axes : (g : ℝ) ≤ log k
  fact : ((g+2).factorial : ℝ) ≤ log k

structure Env (g n k : ℕ) : Prop extends Large g n, Fine g k where
  small : exp k ≤ n

structure EnvJ (n k : ℕ) (j : Axis g → ℕ) : Prop extends Env g n k, LargeJ n j

lemma fine_eventually (g : ℕ) : ∀ᶠ k in atTop, Fine g k := by
  have h : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1e100)),
    h.eventually (eventually_ge_atTop (g : ℝ)),
    h.eventually (eventually_ge_atTop ((g+2).factorial : ℝ))]
    with k a b c using ⟨a,b,c⟩

lemma Fine.eventually (h : Fine g k) (j : Axis g → ℕ) :
    ∀ᶠ n in atTop, EnvJ n k j := by
  filter_upwards [eventually_largeJ j, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (exp k))] with n a b using { h, a with small := b }

@[money_unfold] def η (k : ℕ) : ℝ := 1 / k
/-- Accuracy power with decay exponent r. -/
@[money_unfold] def δ (k : ℕ) (r : ℝ) : ℝ := (k : ℝ) ^ (-r)

lemma Env.bank (h : Env g n k) :
    exp 1e100 ≤ k ∧ exp k ≤ n ∧ exp n ≤ T g n ∧ (g : ℝ) ≤ log k :=
  ⟨h.big, h.small, by money only [h.N_lo, h.T_lo], h.axes⟩

lemma Env.rich (h : Env g n k) : exp 1e100 ≤ k ∧ exp k ≤ T g n := by money only [h.bank]

namespace Fine
variable (h : Fine g k)
include h

lemma kpos : 0 < k := by money only [h.big]
lemma ηpos : 0 < η k := by money only [h.big]
lemma ηlt : η k < 1 := by money only [h.big]

end Fine

/-- Factor count T^6 (power of 2). -/
def sizeExp (g n : ℕ) := tStage g n * 6
def sizeN (g n : ℕ) : ℕ := 2 ^ sizeExp g n

/-- Horizon in ticks per candidate. -/
def horizon (g n : ℕ) : ℕ := Tn g n ^ 5

lemma size_pos (g n : ℕ) : 0 < sizeN g n := pow_pos (by decide) _

lemma horizon_pos (g n : ℕ) : 0 < horizon g n := pow_pos (Tn_pos g n) _

@[money_add sizeN]
lemma cast_size (g n : ℕ) : (sizeN g n : ℝ) = T g n ^ 6 := by
  rw [sizeN, sizeExp, pow_mul, ← Tn_eq_pow, Nat.cast_pow, cast_Tn]

@[money_add horizon]
lemma cast_horizon (g n : ℕ) : (horizon g n : ℝ) = T g n ^ 5 := by
  rw [horizon, Nat.cast_pow, cast_Tn]

abbrev Factor (g n : ℕ) := Fin (sizeN g n)
instance instNeZeroSizeN : NeZero (sizeN g n) := ⟨(size_pos g n).ne'⟩

/-- Information capacity. -/
def seats (g n k : ℕ) (I : ℝ) : ℕ :=
  if T g n ^ (1.5 : ℝ) ≤ I then ⌊(1 - δ k 0.9) * k * I⌋₊ else 0

lemma Env.seats_lo (h : Env g n k) (I : ℝ) :
    (1 - δ k 0.9) * k * I - T g n ^ (1.6 : ℝ) ≤ seats g n k I := by
  unfold seats
  split <;> rename_i e <;> money only [e, h.rich]

/-- Information suitable for trials. -/
@[money_unfold]
def Trial (g n : ℕ) (I : ℝ) : Prop :=
  T g n ^ (1.5 : ℝ) ≤ I ∧ I ≤ T g n ^ (2.5 : ℝ)

lemma Trial.of_seats {I : ℝ} (hi : I ≤ T g n ^ (2.5 : ℝ)) (p : 0 < seats g n k I) :
    Trial g n I := by
  unfold seats at p
  split at p
  · exact ⟨by assumption, hi⟩
  · omega

@[money_unfold] def dt (g n : ℕ) (I : ℝ) : ℝ := 2 * I / sizeN g n

namespace Trial
variable {I : ℝ}

lemma pos (t : Trial g n I) : 0 < I :=
  (rpow_pos_of_pos (T_pos g n) _).trans_le t.1

lemma dt_pos (t : Trial g n I) : 0 < dt g n I :=
  div_pos (mul_pos (by norm_num) t.pos) (Nat.cast_pos.mpr (size_pos ..))

lemma count (t : Trial g n I) (h : Env g n k) :
    (seats g n k I : ℝ) ≤ (1 - δ k 0.9) * k * I := by
  rw [seats, ite_eq_left t.1]
  exact Nat.floor_le (by money only [h.big, t.pos])

end Trial
end OAI.NumberTheory.BSD.RADCOM.Find.Search
