module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Weight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch

/-!
# Gear schedule on a Zoom axis

`k n` selects a dyadic exponent; horizontal scale parameter p = 2^(k n).
Fine means p polynomially bounded. High keeps p above 1.25 n (for zooming
out from Gear). Probe pins n at 1.5 p (for zooming in to Gear).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter
open scoped NNReal ENNReal

variable (k : ℕ → ℕ)

abbrev oct : HR := uf.cls fun n => 2 ^ k n
abbrev Fine : Prop := POL (oct k)
abbrev High : Prop := ∀ᶠ n in uf.f, 5*n ≤ 4*2^(k n)
abbrev Probe : Prop := ∀ᶠ n in uf.f, 3*2^(k n) = 2*n

def G : HR := uf.cls fun n => ↑(g (k n))
def W : HR := uf.cls fun n => ↑(w (k n))

lemma one_le_oct : 1 ≤ oct k := by growth

lemma one_le_G : 1 ≤ G k := by
  unfold G
  ultra with n
  exact one_le_g _

lemma one_le_W : 1 ≤ W k := by
  unfold W
  ultra with n
  exact one_le_w _

lemma oct_pos : 0 < oct k := zero_lt_one.trans_le (one_le_oct _)
lemma G_pos : 0 < G k := zero_lt_one.trans_le (one_le_G _)
lemma W_pos : 0 < W k := zero_lt_one.trans_le (one_le_W _)

lemma oct_succ : oct (fun n => k n + 1) = oct k * 2 := by
  unfold oct
  ultra with n
  rw [pow_succ]

lemma W_succ : W (fun n => k n + 1) = W k * G (fun n => k n + 1) ^ 4 := by
  unfold W G
  ultra with n
  simp [w_succ]

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
