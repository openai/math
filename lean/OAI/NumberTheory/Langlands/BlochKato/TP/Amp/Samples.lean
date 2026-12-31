module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Schedule

/-!
# Schedules: cofinality, shifts, Probe
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter
open scoped NNReal ENNReal

variable {k j : ℕ → ℕ}

lemma oct_le (h : ∀ᶠ n in uf.f, j n ≤ k n) : oct j ≤ oct k := by growth [h]

lemma G_le (h : ∀ᶠ n in uf.f, j n ≤ k n) : G j ≤ G k := by
  unfold G; ultra
  filter_upwards [h] with n hn
  exact NNReal.coe_le_coe.mpr (g_mono hn)

lemma W_le (h : ∀ᶠ n in uf.f, j n ≤ k n) : W j ≤ W k := by
  unfold W; ultra
  filter_upwards [h] with n hn
  exact NNReal.coe_le_coe.mpr (w_mono hn)

lemma W_gap (h : ∀ᶠ n in uf.f, j n < k n) : W j * G k ^ 4 ≤ W k := by
  unfold W G; ultra
  filter_upwards [h] with n hn
  cases hk : k n with
  | zero => omega
  | succ t =>
    rw [w_succ t, NNReal.coe_mul, NNReal.coe_pow]
    exact mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr (w_mono (show j n ≤ t by omega))) (by positivity)

lemma fine_const (k : ℕ) : Fine (fun _ => k) := by growth [huge_N]

lemma Fine.smaller (hk : Fine k) (h : ∀ᶠ n in uf.f, j n ≤ k n) : Fine j :=
  hk.of_le (oct_pos _).le (oct_le h)

lemma Fine.shift (hk : Fine k) (c : ℕ) : Fine (fun n => k n + c) := by
  have e : oct (fun n => k n + c) = oct k * oct (fun _ => c) := by
    unfold oct; ultra with n
    rw [pow_add]
  unfold Fine
  exact e.symm ▸ hk.mul (fine_const c)

lemma Fine.succ (hk : Fine k) : Fine (fun n => k n + 1) := hk.shift 1

lemma Fine.plus (hk : Fine k) (hj : Fine j) : Fine (fun n => k n + j n) := by
  have e : oct (fun n => k n + j n) = oct k * oct j := by
    unfold oct; ultra with n
    rw [pow_add]
  unfold Fine
  exact e.symm ▸ hk.mul hj

lemma Fine.larger (hk : Fine k) (hj : Fine j) : Fine (fun n => max (k n) (j n)) :=
  (hk.plus hj).smaller (.of_forall fun n => by omega)

lemma High.larger (hj : High j) (h : ∀ᶠ n in uf.f, j n ≤ k n) : High k := by
  filter_upwards [hj, h] with n hj h
  exact hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

lemma High.tendsto (hk : High k) : Tendsto k uf.f atTop := by
  apply tendsto_atTop.mpr
  intro m
  growth [hk, huge_N]

lemma Probe.tendsto (hk : Probe k) : Tendsto k uf.f atTop := by
  apply tendsto_atTop.mpr
  intro m
  growth [hk, huge_N]

lemma Probe.fine (hk : Probe k) : Fine k := by growth [hk, huge_N]

lemma Probe.high (hk : Probe k) : High (fun n => k n + 1) := by
  filter_upwards [hk] with n hn
  rw [pow_succ]
  omega

lemma sample_seq {x : ℕ → ℝ} (hx : POL' x) :
    ∃ k, Fine k ∧ High k ∧ ∀ n, x n < 2 ^ (k n : ℕ) := by
  choose j small big using fun n =>
    exists_nat_pow_near (le_max_left 1 (max (x n) (2*n))) (show (1:ℝ) < 2 by norm_num)
  have hj : Fine j := by
    growth [hx, huge_N, Eventually.of_forall (f := uf.f) small]
  refine ⟨_, hj.succ, ?_, fun n =>
    lt_of_le_of_lt (by exact le_max_of_le_right (le_max_left ..)) (big n)⟩
  growth [Eventually.of_forall (f := uf.f) big]

lemma sample {x : HR} (hx : POL x) : ∃ k, Fine k ∧ High k ∧ x < oct k := by
  have h : POL' x.rep := by growth [hx]
  obtain ⟨k, f, hi, b⟩ := sample_seq h
  exact ⟨k, f, hi, by growth [Eventually.of_forall (f := uf.f) b]⟩

/-- k ≥ j pointwise. -/
lemma Fine.sample_above (hj : Fine j) {x : ℕ → ℝ} (hx : POL' x) :
    ∃ k ≥ j, Fine k ∧ High k ∧ ∀ n, x n < 2 ^ (k n : ℕ) := by
  obtain ⟨k, f, hi, b⟩ := sample_seq hx
  exact ⟨_, fun _ => le_max_left .., hj.larger f,
    hi.larger (.of_forall fun _ => le_max_right ..), fun n =>
      (b n).trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right ..))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
