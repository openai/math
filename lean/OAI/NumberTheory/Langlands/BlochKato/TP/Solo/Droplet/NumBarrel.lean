module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.VialBasic

/-! # Intermediate denominator -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

namespace Droplet

open Scale Filter

variable {p : ℕ} [Fact p.Prime]

def steep (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊
def dropSize (p n : ℕ) : ℝ := (p : ℝ) ^ steep n
def bin (p n : ℕ) : ℤ := (p : ℤ) ^ (height p n - steep n)

lemma drop_pos (n) : 0 < dropSize p n := by
  have : 1 < p := (Fact.out : p.Prime).one_lt
  unfold dropSize
  positivity

lemma bin_pos (n) : 0 < bin p n := by
  have : 1 < p := (Fact.out : p.Prime).one_lt
  unfold bin
  positivity

lemma den_bin : Den (uf.cls (bin p)) := by
  apply (den_Level (Fact.out : p.Prime).one_lt).of_dvd
  · ultra with i
    exact bin_pos i
  · apply (cls_dvd ..).mpr
    exact Eventually.of_forall fun i => by
      simp only [bin, level, Nat.cast_pow]
      exact pow_dvd_pow _ (Nat.sub_le ..)

private lemma rise : ∀ᶠ n in uf.f, steep n ≤ height p n := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  growth unfold [steep, height, unit, q] [hp, huge_N]

lemma drop_bin : ∀ᶠ n in uf.f, dropSize p n * (bin p n : ℝ) = level p n := by
  filter_upwards [rise (p := p)] with n hn
  simp only [dropSize, bin, level, Int.cast_pow, Int.cast_natCast, Nat.cast_pow,
    ← pow_add, Nat.add_sub_cancel' hn]

private lemma spills {c} (hc : QP c) : c < uf.cls (dropSize p) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  growth +allPairs unfold [dropSize, steep] [hp, huge_N, hc]

lemma tendsto_drop : Tendsto (dropSize p) uf.f atTop :=
  tendsto_atTop.2 fun b => (uf.cls_le _ _).mp (spills (qp_std b)).le

private lemma drop_exact :
    uf.cls (dropSize p) * (uf.cls (bin p)).intReal = (Level p).intReal := by
  unfold Level
  ultra
  simpa using drop_bin (p := p)

lemma gap (z) (hz : QP z) :
    z * (uf.cls (bin p)).intReal < Q.intReal := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : 0 < uf.std (p : ℝ) := by ultra with i; positivity
  refine lt_of_mul_lt_mul_right ?_ hp'.le
  rw [mul_right_comm]
  refine lt_of_le_of_lt ?_ (Level_lt hp)
  rw [← drop_exact]
  exact mul_le_mul_of_nonneg_right (spills (hz.mul (qp_std _))).le
    (zero_le_one.trans den_bin.one_le)

lemma drop_capacity (C : ℕ) :
    ∀ᶠ n in uf.f, dropSize p n ^ C ≤ (p : ℝ) ^ height p n := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  growth unfold [dropSize, steep, height, unit, q] [hp, huge_N]

lemma drop_small (C : ℕ) :
    topCut * uf.cls (dropSize p) ^ C ≤ (uf.cls (bin p)).intReal := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h : (-N.sqrt).exp * uf.cls (dropSize p) ^ (C + 1) ≤ 1 := by
    growth unfold [dropSize, steep] [hp, huge_N]
  have hp' : 0 < uf.cls (dropSize p) := by ultra with i; exact drop_pos i
  apply le_of_mul_le_mul_right _ hp'
  rw [topCut, mul_assoc, mul_assoc, ← pow_succ]
  apply le_trans (b := Q.intReal) (mul_le_of_le_one_right
    (zero_le_one.trans den_Q.one_le) h)
  apply (Q_le_Level hp).trans
  rw [mul_comm, drop_exact]

end Droplet
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
