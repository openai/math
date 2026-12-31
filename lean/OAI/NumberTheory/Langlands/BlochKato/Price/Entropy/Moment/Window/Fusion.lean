module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment

/-!
# Comparing root limits and expanding blocks

The growth argument for one-sided moments. Here we factor out the actual
arrows; a commutative monoid with sub/supermultiplicative estimates
suffices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Entropy.Moment

open Real Set Filter Topology

variable {G : Type} [CommMonoid G]

/-- Price windows, with a quantitative root gap. -/
structure Window (G : Type) [CommMonoid G] where
  upper : G → ℝ
  lower : G → ℝ
  nn x : 0 ≤ lower x
  le x : lower x ≤ upper x
  sub x y : upper (x * y) ≤ upper x * upper y
  sup x y : lower x * lower y ≤ lower (x * y)
  gap x : ∃ p A, 0 < p ∧ ∀ n, 0 < n →
    rt n (upper (x ^ n)) - rt n (p * lower (x ^ n)) ≤ A * error n

namespace Window

variable (w : Window G) (x y : G)

def value := sInf ((fun n => rt n (w.upper (x ^ n))) '' Ioi 0)

lemma un (x) : 0 ≤ w.upper x := (w.nn x).trans (w.le x)

private lemma powers {k : ℕ} (hk : 0 < k) :
    w.lower x ^ k ≤ w.lower (x ^ k) ∧ w.upper (x ^ k) ≤ w.upper x ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    simp only [pow_succ]
    exact ⟨(mul_le_mul_of_nonneg_right ih.1 (w.nn x)).trans (w.sup ..),
      (w.sub ..).trans (mul_le_mul_of_nonneg_right ih.2 (w.un x))⟩

private lemma rt_through {a : ℝ} (ha : 0 ≤ a) {n j : ℕ} (hj : 0 < j) :
    rt (n * j) (a ^ j) = rt n a := by
  rw [rt, ← Real.rpow_natCast_mul ha, Nat.cast_mul, mul_inv_rev, mul_inv_cancel_left₀ (by positivity)]
  rfl

private lemma lo n (hn : 0 < n) : rt n (w.lower (x ^ n)) ≤ w.value x := by
  refine le_csInf ⟨_, 1, mem_Ioi.mpr zero_lt_one, rfl⟩ ?_
  rintro _ ⟨j, hj, rfl⟩
  dsimp
  rw [← rt_through (w.nn _) hj, ← rt_through (w.un _) hn, Nat.mul_comm]
  refine rt_le (pow_nonneg (w.nn _) _) ((w.powers _ hj).1.trans ((w.le _).trans ?_))
  rw [pow_right_comm]
  exact (w.powers _ hn).2

private lemma hi n (hn : 0 < n) : w.value x ≤ rt n (w.upper (x ^ n)) := by
  refine csInf_le ?_ ⟨_, hn, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨j, _, rfl⟩
  exact rpow_nonneg (w.un _) _

lemma limits :
    Tendsto (fun n => rt n (w.upper (x ^ n))) atTop (𝓝 (w.value x)) ∧
      Tendsto (fun n => rt n (w.lower (x ^ n))) atTop (𝓝 (w.value x)) := by
  obtain ⟨_, _, p, g⟩ := w.gap x
  exact squeeze p (fun _ => w.nn _) (w.lo x) (w.hi x) g

lemma zero_le : 0 ≤ w.value x :=
  le_trans (rpow_nonneg (w.nn _) _) (w.lo x 1 one_pos)

lemma value_le : w.value x ≤ w.upper x := by simpa [rt] using w.hi x 1 one_pos

lemma mul : w.value (x * y) = w.value x * w.value y := by
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto' (w.limits _).1 ((w.limits x).1.mul (w.limits y).1) ?_
    intro n
    rw [mul_pow, ← rt_mul (w.un _) (w.un _)]
    exact rt_le (w.un _) (w.sub ..)
  · refine le_of_tendsto_of_tendsto' ((w.limits x).2.mul (w.limits y).2) (w.limits _).2 ?_
    intro n
    rw [mul_pow, ← rt_mul (w.nn _) (w.nn _)]
    exact rt_le (mul_nonneg (w.nn _) (w.nn _)) (w.sup ..)

private lemma cushion {a : ℝ} (ha : w.value x < a) :
    ∃ c, 0 < c ∧ ∀ n : ℕ, w.upper (x ^ n) ≤ c * a ^ n := by
  have pa := (w.zero_le x).trans_lt ha
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and ((w.limits x).1.eventually (gt_mem_nhds ha)))
  obtain ⟨b, hb⟩ := ((finite_Iio k).image (fun n => w.upper (x ^ n) / a ^ n)).bddAbove
  refine ⟨max 1 b, by positivity, fun n => ?_⟩
  rcases lt_or_ge n k with l|g
  · exact (div_le_iff₀ (by positivity)).mp ((hb ⟨_, l, rfl⟩).trans (le_max_right ..))
  obtain ⟨p, h⟩ := hk n g
  change rt n _ < a at h
  have i := pow_le_pow_left₀ (rpow_nonneg (w.un _) _) h.le n
  rw [Real.rpow_inv_natCast_pow (w.un _) p.ne'] at i
  exact i.trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))

variable (z : G) (split : ∀ t, w.upper (z * t) = w.upper (x * t) + w.upper (y * t))
include split

private lemma expand_low (n : ℕ) (t : G) :
    (w.value x + w.value y) ^ n * w.value t ≤ w.upper (z ^ n * t) := by
  induction n generalizing t with
  | zero => simpa using w.value_le t
  | succ n ih =>
    rw [pow_succ', pow_succ' z, mul_assoc z, split, mul_left_comm x, mul_left_comm y]
    refine le_trans (le_of_eq ?_) (add_le_add (ih (x * t)) (ih (y * t)))
    rw [w.mul x, w.mul y]
    ring

private lemma expand_high {a b : ℝ} (ha : w.value x < a) (hb : w.value y < b) :
    w.value z ≤ a + b := by
  obtain ⟨c, pc, hc⟩ := w.cushion x ha
  obtain ⟨d, pd, hd⟩ := w.cushion y hb
  have pa := (w.zero_le x).trans_lt ha
  have pb := (w.zero_le y).trans_lt hb
  have expand (n i j : ℕ) :
      w.upper (z ^ n * (x ^ i * y ^ j)) ≤ c * d * (a + b) ^ n * a ^ i * b ^ j := by
    induction n generalizing i j with
    | zero =>
      rw [pow_zero, one_mul]
      exact (w.sub ..).trans ((mul_le_mul (hc _) (hd _) (w.un _) (by positivity)).trans_eq (by ring))
    | succ n ih =>
      rw [pow_succ' z, mul_assoc z, split, mul_left_comm x, mul_left_comm y,
        mul_left_comm y (x ^ i), ← mul_assoc x, ← pow_succ', ← pow_succ']
      exact (add_le_add (ih ..) (ih ..)).trans_eq (by ring)

  have h := (tendsto_rt (mul_pos pc pd)).mul_const (a + b)
  rw [one_mul] at h
  refine le_of_tendsto_of_tendsto (w.limits z).1 h ?_
  filter_upwards [eventually_gt_atTop 0] with n p
  have e := expand n 0 0
  simp only [pow_zero, mul_one] at e
  exact (rt_le (w.un _) e).trans_eq (by rw [rt_mul (by positivity) (by positivity), rt_pow (by positivity) p])

/-- Expansion transfers block additivity through regularization.
Here in the monoid formulation, `split` stands for additivity of
`upper` on blocks together with distributivity of tensor product. -/
lemma block (unit : w.value 1 = 1) :
    w.value z = w.value x + w.value y := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add (fun ε p => ?_)
    have hi := w.expand_high x y z split (a := w.value x + ε / 2) (b := w.value y + ε / 2)
      (by linarith) (by linarith)
    exact hi.trans_eq (by ring)
  · apply ge_of_tendsto (w.limits z).1
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e := w.expand_low x y z split n 1
    rw [unit, mul_one, mul_one] at e
    have p := add_nonneg (w.zero_le x) (w.zero_le y)
    exact (rt_pow p hn).ge.trans (rt_le (pow_nonneg p _) e)

end Window

end Entropy.Moment

end OAI.NumberTheory.Langlands.BlochKato.Price
