module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Chebyshev
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# CX feedback parameter arithmetic

In the regeneration argument for CX, feedback must cost much less than
the available duration sum of the q-pins in order for residue and recycling
to both work. Here `T` is a polynomial scale allowed to cover other fees.
We establish a parametrization giving the q mass gain against the cost
of covering the entire corresponding geometric band (even charging
polylogarithmic factors for each sub-band).

No PNT required here; just Chebyshev on ratio-bounded shells.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Finset Filter Real



/-- Primes through time `y` (log units). -/
def flask (y : ℝ) : Finset Nat.Primes :=
  (range (⌊exp y⌋₊ + 1)).subtype Nat.Prime

lemma flask_mem (y : ℝ) (q : Nat.Primes) :
    q ∈ flask y ↔ (q.val : ℝ) ≤ exp y := by
  unfold flask Nat.Primes at *
  simp [Nat.le_floor_iff (exp_pos y).le]

lemma flask_mono : Monotone flask := fun _ _ h _ e =>
  (flask_mem _ _).2 (((flask_mem _ _).1 e).trans (exp_le_exp.2 h))

private theorem flask_sum (y : ℝ) :
    ∑ q ∈ flask y, log (q.val : ℝ) = Chebyshev.theta (exp y) := by
  rw [Chebyshev.theta_eq_sum_primesLE]
  refine sum_bij (fun q _ => q.val) ?_ ?_ ?_ (by intros; rfl)
  · intro q h
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((flask_mem _ _).1 h), q.prop⟩
  · intros; exact Subtype.ext ‹_›
  · intro b h
    obtain ⟨h, hb⟩ := Nat.mem_primesLE.mp h
    exact ⟨⟨b,hb⟩, (flask_mem _ _).2 (Nat.le_floor_iff (exp_pos _).le |>.1 h), rfl⟩

private theorem flask_small : ∀ y ≥ 1000,
    exp y / 4 ≤ Chebyshev.theta (exp y) := by
  intro t ht
  refine le_trans ?_ (Chebyshev.theta_ge' (by growth [ht]))
  growth +allPairs [ht]


private def cal (y : ℝ) : ℝ :=
  ∑ q ∈ flask y, log (q.val : ℝ) / (q.val : ℝ)

lemma log_qpos (q : Nat.Primes) : 0 < log (q.val : ℝ) :=
  log_pos (by exact_mod_cast q.prop.one_lt)

private theorem cal_mono : Monotone cal := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg (flask_mono h)
    fun q _ _ => div_nonneg (log_qpos q).le (by positivity)

private theorem cal_step {y : ℝ} (hy : 1000 ≤ y) :
    1/8 ≤ cal (y+8) - cal y := by
  have h : flask y ⊆ flask (y+8) := flask_mono (by linarith)
  unfold cal
  rw [← sum_sdiff_eq_sub h]
  calc 1/8 ≤ ∑ q ∈ flask (y+8) \ flask y, log (q.val : ℝ) / exp (y+8) := by
        rw [← sum_div, sum_sdiff_eq_sub h, flask_sum, flask_sum]
        apply (le_div_iff₀ (exp_pos _)).2
        apply le_sub_iff_add_le.mpr
        apply le_trans (add_le_add (le_refl _) (Chebyshev.theta_le_log4_mul_x (exp_pos _).le))
        apply le_trans _ (flask_small _ (by linarith))
        growth [hy]
       _ ≤ _ := sum_le_sum fun q hq =>
        div_le_div_of_nonneg_left (log_qpos q).le
          (by exact_mod_cast q.prop.pos)
          ((flask_mem _ _).1 (mem_sdiff.1 hq).1)


def spring (R : ℝ) := flask (2*R) \ flask R

theorem mem_spring (R : ℝ) (q : Nat.Primes) :
    q ∈ spring R ↔ R < log (q.val : ℝ) ∧ log (q.val : ℝ) ≤ 2*R := by
  have h : (0 : ℝ) < q.val := by exact_mod_cast q.prop.pos
  rw [spring, Finset.mem_sdiff, flask_mem, flask_mem, lt_log_iff_exp_lt h,
    log_le_iff_le_exp h, not_le, and_comm]

theorem sum_spring {R : ℝ} (h : 1000 ≤ R) :
    R/128 ≤ ∑ q ∈ spring R, log (q.val : ℝ) / (q.val : ℝ) := by
  have step (n : ℕ) : (n:ℝ)/8 ≤ cal (R+n*8) - cal R := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [show R + (n + 1 : ℝ)*8 = (R+n*8)+8 by ring]
      linarith [cal_step (show 1000 ≤ R+n*8 by linarith)]
  rw [spring, sum_sdiff_eq_sub (flask_mono (show R ≤ 2*R by linarith))]
  apply le_trans _ (sub_le_sub_right (cal_mono (show R+⌊R/8⌋₊*8 ≤ 2*R by growth [h])) (cal R))
  exact le_trans (by growth [h]) (step ⌊R/8⌋₊)

theorem card_spring (R : ℝ) : ((spring R).card : ℝ) ≤ exp (2*R)+1 := by
  apply le_trans _ (add_le_add_left (Nat.floor_le (exp_pos _).le) 1)
  norm_cast
  rw [← card_range (_+1)]
  apply card_le_card_of_injOn (fun q : Nat.Primes => q.val) _ Nat.Primes.coe_nat_injective.injOn
  exact fun q h => mem_range.mpr (Nat.lt_succ_iff.mpr
    (Nat.le_floor ((flask_mem _ _).1 (Finset.mem_sdiff.1 h).1)))


/-- Number of lever knobs. -/
def steps (R : ℝ) := ⌈2000*R⌉₊+2

/-- Nominal frequency of knob `j`. -/
def freq (T : ℝ) (j : ℕ) := T * exp (-(j:ℝ)/1000)

theorem freq_pos {T : ℝ} (ht : 0 < T) (j : ℕ) : 0 < freq T j := by
  unfold freq; positivity

/-- Covering the relevant frequency range. -/
theorem pick_freq {T R : ℝ} (ht : 0 < T) {q : Nat.Primes} (hq : q ∈ spring R)
    {a : ℝ} (al : T / (q.val : ℝ) ≤ a) (ah : a ≤ T) :
    ∃ j < steps R, freq T j ≤ a ∧ a ≤ 1.005 * freq T j := by
  have qpos : (0:ℝ) < q.val := by exact_mod_cast q.prop.pos
  have ap : 0 < a := (div_pos ht qpos).trans_le al
  have lp := Real.log_le_log ap ah
  let c := log T - log a
  let j := ⌈1000*c⌉₊
  have h1 : 1000*c ≤ (j:ℝ) := Nat.le_ceil _
  have h2 : (j:ℝ) < 1000*c+1 := Nat.ceil_lt_add_one (by dsimp [c]; linarith)
  refine ⟨j, ?_, ?_, ?_⟩
  · have h := Real.log_le_log (div_pos ht qpos) al
    rw [log_div ht.ne' qpos.ne'] at h
    have u := ((mem_spring _ _).mp hq).2
    suffices j ≤ ⌈2000*R⌉₊ from lt_of_le_of_lt this (Nat.lt_add_of_pos_right (by decide))

    exact Nat.ceil_mono (by dsimp [c]; linarith)
  · rw [← Real.log_le_log_iff (freq_pos ht _) ap, freq, log_mul ht.ne' (exp_pos _).ne', log_exp]
    dsimp [c] at h1; linarith
  · have h : 1 / 1000 ≤ log 1.005 := by
      exact le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (x := 1.005) (by norm_num))
    rw [← Real.log_le_log_iff ap (mul_pos (by norm_num) (freq_pos ht _)),
        log_mul (by norm_num) (freq_pos ht _).ne', freq, log_mul ht.ne' (exp_pos _).ne', log_exp]
    dsimp [c] at h2; linarith

/-- Number of lever bits. `x` will be some large parameter,
`x ≍ log(N)` in the estimates. -/
def bits (x : ℝ) (j : ℕ) := ⌈(j+1)*x^10⌉₊

lemma bits_ge (x : ℝ) (j : ℕ) : (j+1)*x^10 ≤ (bits x j : ℝ) :=
  Nat.le_ceil _

lemma bits_lt (x : ℝ) (j : ℕ) : (bits x j : ℝ) < (j+1)*x^10 + 1 :=
  Nat.ceil_lt_add_one (by positivity)



/-- Feedback fee comparison, uniformly in the skip size `R`. -/
theorem sum_freq :
    ∃ K : ℝ, ∀ (T x R : ℝ), 0 < T → 1 ≤ x →
      ∑ j ∈ range (steps R), freq T j * (bits x j + 1 : ℝ) ≤ T*x^10*K := by
  let r := exp (-1/1000)
  have hr : ‖r‖ < 1 := by
    simpa [r, Real.norm_eq_abs] using (show exp (-1/1000) < 1 by norm_num)
  let c : ℕ → ℝ := fun j => (j+3)*r^j
  have hc : Summable c := by
    simpa [c, add_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
        ((summable_pow_mul_geometric_of_norm_lt_one 0 hr).mul_left 3)
  refine ⟨∑' j : ℕ, c j, fun T x R ht hx => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hc.sum_le_tsum (range (steps R)) (by unfold c r; intros; positivity))
      (by positivity : 0 ≤ T*x^10))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have bnd : bits x j + 1 ≤ x^10*(j+3) := by
    linarith [bits_lt x j, one_le_pow₀ (n := 10) hx]
  apply le_trans (mul_le_mul_of_nonneg_left bnd (freq_pos ht _).le)
  dsimp [freq, c, r]
  rw [← Real.exp_nat_mul, show -(j:ℝ)/1000 = j*(-1/1000:ℝ) by ring]
  exact le_of_eq (by ring)


end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
