module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Springs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Growth

/-!
# Growth rates for regeneration

Explicit choices of number of levers, bit budgets and associated rates as
functions of the large parameter n in the TP comparison.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Filter Real Scale

/-- Log parameter. -/
def l (n : ℕ) := log (n : ℝ)
def time (n : ℕ) : ℝ := (n : ℝ)^12

/-- To get plenty of primes, we take a huge window for log q. -/
def win (n : ℕ) : ℝ := l n ^ 100
def basket (n : ℕ) := spring (win n)

def count (n : ℕ) := steps (win n)
def knob (n j : ℕ) := freq (time n) j
def bit (n j : ℕ) := bits (l n) j

/-- Per prime aperture (pin length). -/
def duration (n : ℕ) (q : Nat.Primes) : ℝ :=
  time n * log q.val / (1000 * q.val)

/-- Toll per round (costs paid with ∞ pins); may need
infinitely many rounds if the recurrence isn't of fixed length,
so fixed length matters. -/
def toll (n : ℕ) : ℝ := time n * l n ^ 20

/-- The small error amount per doubling-of-the-scale step in relative
radius estimates; shrinks geometrically in depth j of the lever. -/
def loss (n j : ℕ) : ℝ := exp (-((j:ℝ) + 1) * l n ^ 4)

/-- Entropy saving factor to pay for a step. Faster than polynomial.
Use this when total volumes encountered are of polynomial growth only. -/
def cool (n : ℕ) : ℝ := exp (l n ^ 2)


/-- Lever normalization. -/
def mag (n j : ℕ) : ℝ := (2:ℝ)^bit n j
def clicks (n : ℕ) : ℕ := ((List.range (count n)).map (bit n)).sum

lemma win_nonneg (n : ℕ) : 0 ≤ win n := by unfold win; positivity
lemma time_nonneg (n : ℕ) : 0 ≤ time n := by unfold time; positivity
lemma duration_nonneg (n : ℕ) (q : Nat.Primes) : 0 ≤ duration n q := by
  have := log_qpos q
  have := time_nonneg n
  unfold duration
  positivity
lemma toll_nonneg (n : ℕ) : 0 ≤ toll n := by unfold toll time; positivity
lemma loss_pos (n j : ℕ) : 0 < loss n j := exp_pos _
lemma one_le_mag (n j : ℕ) : 1 ≤ mag n j := one_le_pow₀ (by norm_num)
lemma one_le_cool (n : ℕ) : 1 ≤ cool n := one_le_exp (sq_nonneg _)
lemma count_pos (n : ℕ) : 0 < count n := by unfold count steps; omega

-- ratio savings
lemma loss_succ (n j : ℕ) : loss n (j+1) = loss n 0 * loss n j := by
  rw [loss, loss, loss, ← exp_add]
  push_cast
  ring_nf

lemma loss_antitone (n : ℕ) : Antitone (loss n) := fun _ _ h =>
  exp_monotone (mul_le_mul_of_nonneg_right
    (neg_le_neg (by exact_mod_cast Nat.add_le_add_right h 1)) (by positivity))


lemma pl_win : PL' win := by growth unfold [win, l] [huge_N]
lemma pl_count : PL' (fun n => count n) := by growth unfold [count, steps] [huge_N, pl_win]

lemma ae_time : ∀ᶠ n in uf.f, 0 < time n := by growth unfold [time] [huge_N]
lemma ae_basket : ∀ᶠ n in uf.f, (basket n).Nonempty := by
  have h : ∀ᶠ n in uf.f, 1000 ≤ win n := by growth unfold [win, l] [huge_N]
  filter_upwards [h] with n hn
  by_contra! hempty
  have := sum_spring hn
  unfold basket at hempty
  rw [hempty, Finset.sum_empty] at this
  linarith

lemma poly_toll : POL' toll := by growth unfold [toll, time, l] [huge_N]

lemma ae_loss : ∀ᶠ n in uf.f, loss n 0 ≤ 1/(10^6 : ℝ) :=
  by growth unfold [loss, l] [huge_N]

lemma ae_cool : ∀ᶠ n in uf.f, 2 ≤ cool n := by growth unfold [cool, l] [huge_N]

lemma ae_mag_loss (C : ℝ) :
    ∀ᶠ n in uf.f, ∀ j,
      10^6 * cool n ^ C ≤ loss n j * mag n j := by
  rw [uf.eventually_forall]
  intro j
  growth unfold [loss, mag, bit, cool, l, bits] [huge_N]


lemma pl_clicks : PL' (fun n => clicks n) := by
  have h : ∀ᶠ n in uf.f, clicks n ≤ count n * bit n (count n) := by
    refine Eventually.of_forall fun n => ?_
    unfold clicks
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [mul_comm]
    simpa [mul_comm] using
      Finset.sum_le_card_nsmul (Finset.range (count n)) (bit n) (bit n (count n))
        (fun j hj => Nat.ceil_mono <| mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.add_le_add_right (Finset.mem_range.mp hj).le 1)
          (by positivity))
  growth unfold [bit,bits,l] [huge_N, pl_count, h]

lemma qp_gain : QP' (fun n => (2:ℝ)^clicks n) :=
  by growth [huge_N, pl_clicks]

lemma ae_toll (cost : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, 0 < time n → ∀ j,
      cost n j ≤ C * knob n j * (bit n j + 1 : ℝ)) :
    ∀ᶠ n in uf.f, ((List.range (count n)).map (cost n)).sum ≤ toll n := by
  obtain ⟨K,hK⟩ := sum_freq
  have g : ∀ᶠ n in uf.f, C*(time n*l n^10*K) ≤ toll n := by
    growth unfold [toll, time, l] [huge_N]
  have g1 : ∀ᶠ n in uf.f, 1 ≤ l n := by growth unfold [l] [huge_N]
  filter_upwards [ae_time, g1, g] with n ht hl hg

  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left (hK _ _ (win n) ht hl) hC) hg)
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by rw [← mul_assoc]; exact h n ht j

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen

