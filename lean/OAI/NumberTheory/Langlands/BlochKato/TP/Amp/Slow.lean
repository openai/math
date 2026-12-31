module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Samples
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Levels

/-!
# Weight increments vs quasipolynomials, weight ceiling vs encoding scale
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Scale Filter
open scoped NNReal ENNReal

variable {k : ℕ → ℕ}

lemma log_G (k : ℕ → ℕ) :
    (G k).log = (uf.cls fun n => (k n : ℝ)).sqrt.exp := by
  unfold G
  ultra with n
  exact log_g _

lemma log_W (k : ℕ → ℕ) :
    (W k).log ≤ 4 * (uf.cls fun n => (k n : ℝ)) * (G k).log := by
  unfold W G
  ultra with n
  exact log_w_le _

lemma fine_iff : Fine k ↔ (uf.cls fun n => (k n : ℝ)) ≼ₙ N.log := by
  constructor <;> intro h <;> growth [h, huge_N]

lemma Fine.log_G (hk : Fine k) : Subpower N (G k).log := by
  rw [Amp.log_G]
  growth +allPairs [fine_iff.mp hk, huge_N]

lemma Fine.log_W (hk : Fine k) : Subpower N (W k).log := by
  growth [hk.log_G, fine_iff.mp hk, huge_N, Amp.log_W k, one_le_W k]

lemma Fine.W_hush (hk : Fine k) : PowerGap (W k) hush := by
  growth unfold [hush] [hk.log_W, huge_N, one_le_W k]

lemma Fine.G_hush (hk : Fine k) : PowerGap (G k) hush := by
  growth unfold [hush] [hk.log_G, huge_N, one_le_G k]

lemma gap {x : HR} (hx : QP x) (hk : Moderate (oct k) N) :
    PowerGap x (G k) := by
  growth +allPairs [hx, hk, huge_N, log_G k, one_le_G k]

lemma Probe.mod (hk : Probe k) : Moderate (oct k) N := by growth [hk, huge_N]
lemma High.mod (hk : High k) : Moderate (oct k) N := by growth [hk, huge_N]

lemma Probe.gap (hk : Probe k) {x : HR} (hx : QP x) : PowerGap x (G k) :=
  Amp.gap hx hk.mod

lemma High.gap (hk : High k) {x : HR} (hx : QP x) : PowerGap x (G k) :=
  Amp.gap hx hk.mod

/-- A pressure gain with slack for extra polynomial losses. -/
lemma gap_win (hk : Moderate (oct k) N) {x : HR} (hx : QP x) {j : ℕ → ℕ}
    (h : ∀ᶠ n in uf.f, j n < k n) :
    W j * x * G k ^ 3 ≤ W k := by
  have hxg : x ≤ G k := by growth [gap hx hk, one_le_G k]
  growth [hxg, one_le_G k, W_gap h, one_le_W j]

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
