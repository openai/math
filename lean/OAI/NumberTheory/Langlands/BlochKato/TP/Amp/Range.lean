module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Band
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Slow

/-!
# Amplitude bands on a range of schedules
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Scale Filter

def Band.V (b : Band) (k : ℕ → ℕ) : HR := uf.cls fun n => ↑(b.v (k n))

lemma Band.one_le_V (b : Band) (k : ℕ → ℕ) : 1 ≤ b.V k := by
  unfold V
  ultra with n
  exact b.one _

lemma Band.V_pos (b : Band) (k : ℕ → ℕ) : 0 < b.V k :=
  zero_lt_one.trans_le (b.one_le_V k)

lemma slow_V (k : ℕ → ℕ) : slow.V k = W k := rfl

variable {k j : ℕ → ℕ}

lemma Band.V_le (b : Band) (h : ∀ᶠ n in uf.f, j n ≤ k n) : b.V j ≤ b.V k := by
  unfold V; ultra
  filter_upwards [h] with n hn
  exact b.mono hn

lemma Band.V_hush' (b : Band) (h : oct k ≼ₙ N^13) : PowerGap (b.V k) hush := by
  obtain ⟨c,hc⟩ := b.mild_all
  have e : ∀ᶠ n in uf.f,
      (b.v (k n) : ℝ) ≤ c * Real.exp (((2 : ℝ)^(k n)) ^ (0.0006 : ℝ)) :=
    .of_forall fun _ => hc _
  growth +allPairs unfold [V, hush] [e, h, b.one_le_V k, huge_N]

lemma Band.V_hush (b : Band) (h : ∀ᶠ n in uf.f, 2^(k n) ≤ n^13) :
    PowerGap (b.V k) hush :=
  b.V_hush' (by growth [h])

lemma Band.V_le_hush (b : Band) (h : ∀ᶠ n in uf.f, 2^(k n) ≤ n^13) :
    b.V k ≤ hush := by growth [b.V_hush h, hush_huge]

lemma Fine.W_le_hush (h : Fine k) : W k ≤ hush := by growth [h.W_hush, hush_huge]

abbrev extended (k : ℕ → ℕ) : ℕ → ℕ := fun n => 6 * k n

lemma Probe.extended_high (h : Probe k) : High (extended k) := by growth [h, huge_N]

lemma Probe.extended_fine (h : Probe k) : Fine (extended k) := by growth [h, huge_N]

lemma Probe.extended_upper (h : Probe k) :
    ∀ᶠ n in uf.f, 2 ^ (extended k n) ≤ n^6 := by growth [h]

lemma Probe.extended_lower (h : Probe k) :
    ∀ᶠ n in uf.f, 4 * n^4 ≤ 2 ^ (extended k n) := by growth [h, huge_N]

lemma Probe.prev_gain (h : Probe k) {x : HR} (hx : QP x) :
    x * W (fun n => k n - 1) ≤ W k / G k := by
  have hj : ∀ᶠ n in uf.f, k n - 1 < k n := by
    filter_upwards [h.tendsto.eventually (eventually_ge_atTop 1)] with n hn
    exact Nat.sub_lt hn (by decide)
  have e := gap_win h.mod hx (j := fun n => k n - 1) hj
  growth [e, one_le_W k, one_le_G k]

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
