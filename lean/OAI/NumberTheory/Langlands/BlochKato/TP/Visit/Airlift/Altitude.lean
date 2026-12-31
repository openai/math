module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Ramp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Cabin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch

/-!
# Numeric checks at large depth

The polynomial cut errors are swamped by the rounding pitch;
the fixed exponentials in n are swamped by the modulus.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Filter Scale Real

def depth (n : ℕ) : ℕ := (n+1)^30
def pitch (n : ℕ) : ℕ := 2^Amp.beat n

lemma depth_top : Tendsto depth atTop atTop :=
  tendsto_atTop_mono (f := id)
    (fun n => (Nat.le_succ n).trans (le_self_pow₀ (by omega) (by decide))) tendsto_id

lemma pitch_pos (n : ℕ) : 0 < pitch n := by unfold pitch; positivity

private lemma band : ∀ᶠ n : ℕ in atTop,
    exp ((n+1:ℝ)/3) ≤ (pitch n:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (500:ℝ))] with n hn
  have h : (n+1:ℝ) ≤ Amp.beat n + 4*(√(n+1:ℝ) + 1) := by
    calc
      _ ≤ Amp.beat n + 4*(⌈√(n+1:ℝ)⌉₊ : ℝ) := by
        unfold Amp.beat
        norm_cast
        omega
      _ ≤ _ := by gcongr; exact (Nat.ceil_lt_add_one (by positivity)).le
  have h' : √(n+1:ℝ) + 1 ≤ (n+1:ℝ)/12 := by
    rw [← le_sub_iff_add_le, sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have ln : 1/2 ≤ Real.log 2 := by
    have p := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at p; linarith
  rw [←Real.le_log_iff_exp_le (by exact_mod_cast pitch_pos n)]
  rw [pitch, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact le_trans (by linarith)
    (mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (Amp.beat n)))

private lemma climbs (m : ℕ) (u : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, u*(n+1:ℝ)^m * exp (n/4) ≤ pitch n * a := by
  have t : Tendsto (fun n : ℕ => (n+1:ℝ)/12) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  filter_upwards [band, ((Real.tendsto_exp_div_pow_atTop m).comp t).eventually
    (eventually_ge_atTop (u*12^m / a))] with n b h
  change u*12^m / a ≤ exp _ / ((n+1:ℝ)/12)^m at h
  rw [div_le_div_iff₀ ha (by positivity), mul_assoc, ←mul_pow] at h
  rw [show 12 * ((n+1:ℝ)/12) = _ from mul_div_cancel₀ _ (by norm_num)] at h
  refine le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le) ?_
  rw [mul_right_comm, ←exp_add]
  exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by linarith)).trans b) ha.le

lemma pitched (s : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, s * exp (n/4) ≤ pitch n * r := by
  simpa only [pow_zero,mul_one] using climbs 0 s hr

lemma fit_along {k : ℕ} (hk : 1 ≤ k) {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s) :
    ∀ᶠ n in atTop, Fit (pitch n) r s ((pad k (depth n))^4) := by
  filter_upwards [depth_top.eventually (eventually_ge_atTop 2),
    climbs (30*4*k*4) (((k:ℝ)^2)^4) (by positivity : 0 < r/s)] with n d h
  have e : (pad k (depth n))^4 ≤ pitch n * (r/s) := by
    refine le_trans (le_mul_of_one_le_right
      (zero_le_one.trans (one_le_pow₀ (pad_one hk d)))
      (Real.one_le_exp (div_nonneg (Nat.cast_nonneg n) (by norm_num) : (0:ℝ) ≤ n/4))) ?_
    rw [depth, pad, lever, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      mul_pow, ← pow_mul _ 30, ← pow_mul _ _ k, ← pow_mul _ (_ * k)]
    exact h
  exact ⟨hs, hr, (one_le_pow₀ (pad_one hk d)).trans e, e⟩

private lemma clearance (u : ℝ) :
    ∀ᶠ n in atTop, u * (pitch n * (2^(20*n) : ℝ)) < dg n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 u)
  have one : 1 ≤ (m:ℝ) := (lt_of_le_of_lt (le_max_left ..) hm).le
  have pm : 0 < m := by exact_mod_cast (zero_lt_one.trans_le one)
  filter_upwards [eventually_ge_atTop (m * (2 * 2^20))] with n hn
  have hd : (m * (2 * 2^20))^(n+1) ≤ dg n :=
    Nat.le_of_dvd (dg_pos n) (pow_dvd_dg n (by positivity)
      (hn.trans ((Nat.le_add_right ..).trans (le_roof n)))
      ((Nat.le_succ _).trans (le_roof n)))
  rw [pitch, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ < (m:ℝ) ^ (n+1) * (2^(Amp.beat n) * 2^(20*n)) := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact ((le_max_right ..).trans_lt hm).trans_le (le_self_pow₀ one (by omega))
    _ ≤ (m * (2 * 2^20) : ℝ) ^ (n+1) := by
      rw [mul_pow, mul_pow (2:ℝ) _ (n+1), ←pow_mul]
      have b : Amp.beat n ≤ n+1 := Nat.sub_le ..
      gcongr <;> norm_num
    _ ≤ _ := by exact_mod_cast hd

lemma deep (k C : ℕ) (r R s H : ℝ) :
    ∀ᶠ n in atTop, (k:ℝ)^3 * 2 * (2^(20*n):ℕ) * cloak (pitch n) k C r R s H < dg n := by
  filter_upwards [clearance ((k:ℝ)^3 * 2 * cloak 1 k C r R s H)] with n h
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine lt_of_eq_of_lt ?_ h
  unfold cloak peeled
  rw [Nat.cast_one]
  ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
