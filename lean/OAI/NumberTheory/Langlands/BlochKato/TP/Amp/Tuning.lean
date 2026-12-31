module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Modulus
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Gain

/-!
# Gear gain vs digitization pitch
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter

abbrev fuzziness (k : ℕ → ℕ) : HR := uf.cls fun n => fuzz (2 ^ (k n))

def overdrive (k : ℕ → ℕ) : HZ := uf.cls fun n => 2 ^ (4*2^(k n) - beat n)

variable {k : ℕ → ℕ}

lemma one_le_fuzziness (k : ℕ → ℕ) : 1 ≤ fuzziness k := by
  unfold fuzziness
  ultra with n
  exact fuzz_one_le _

lemma fuzziness_pos (k : ℕ → ℕ) : 0 < fuzziness k :=
  zero_lt_one.trans_le (one_le_fuzziness k)

lemma Fine.den_overdrive (hk : Fine k) : Den (overdrive k) := by
  apply dyadic
  growth [hk, huge_N]

lemma overdrive_pos (k : ℕ → ℕ) : 0 < overdrive k := by growth unfold [overdrive]

private lemma overdrive_mul (hk : ∀ᶠ n in uf.f, n + 1 ≤ 4*2^(k n)) :
    overdrive k * drone = uf.cls (fun n => gain (2^(k n))) := by
  unfold overdrive drone
  ultra
  filter_upwards [hk] with n hn
  unfold beat
  rw [← pow_add, Nat.sub_add_cancel ((Nat.sub_le ..).trans hn)]
  rfl

lemma High.overdrive_mul (hk : High k) :
    overdrive k * drone = uf.cls (fun n => gain (2^(k n))) := by
  apply Amp.overdrive_mul
  growth [hk, huge_N]

lemma Probe.overdrive_mul (hk : Probe k) :
    overdrive k * drone = uf.cls (fun n => gain (2^(k n))) := by
  apply Amp.overdrive_mul
  growth [hk, huge_N]

lemma High.overdrive_gap (hk : High k) :
    (N/100).exp * fuzziness k ≤ (overdrive k).intReal := by
  growth +allPairs unfold [fuzz, overdrive, beat] [hk, huge_N]

lemma Probe.overdrive_gap (hk : Probe k) :
    (N/100).exp * (overdrive k).intReal ≤ fuzziness k := by
  growth +allPairs unfold [fuzz, overdrive, beat] [hk, huge_N]

lemma qp_headroom {x : HR} (hx : QP x) : x ≤ (N/100).exp := by
  growth +allPairs [hx, huge_N]

lemma High.qp_overdrive (hk : High k) {x : HR} (hx : QP x) :
    x * fuzziness k ≤ (overdrive k).intReal := by
  have e : x ≤ (N/100).exp := qp_headroom hx
  exact (mul_le_mul_of_nonneg_right e (fuzziness_pos k).le).trans hk.overdrive_gap

lemma Probe.qp_overdrive (hk : Probe k) {x : HR} (hx : QP x) :
    x * (overdrive k).intReal ≤ fuzziness k := by
  have e : x ≤ (N/100).exp := qp_headroom hx
  apply le_trans _ hk.overdrive_gap
  exact mul_le_mul_of_nonneg_right e (by growth [overdrive_pos k])

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
