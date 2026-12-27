module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Characteristic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Assembly.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket

open Common Raw SharedCat Filter BSD.Bound
open scoped Formal.Lengths

private lemma bound (P : Profile) {S : Finset Nat.Primes} (hS : P.T + 20 ≤ Node.reach S)
    (M : FRep (GalS ℚ S)) :
    ∃ g : Growth, ∀ (C : P4.Context) (Y : Yard), Y.toProfile = P → ↑Y.V ⊆ C.model.axes →
      ∀ D : Sheet C, (∀ x ∈ Y.V, D.width x = P.b) →
      (∀ i : ℤ, i ≤ Y.n - 4 → FinLen (principal M D Y.V i)) ∧
      |truncated M D Y.V| ≤ g Y.n * (10 * Real.exp 1 / P.b)^Y.n := by
  exact Assembly.bound P hS M

private lemma power (P : Growth) : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, P n ≤ (n : ℝ)^k := by
  obtain ⟨d,h⟩ := P.power
  refine ⟨2*d, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_mul]
  exact (h n (by positivity)).trans (pow_le_pow_left₀ (by positivity) (by nlinarith) _)

private lemma absorb (k : ℕ) {r ε : ℝ} (hr : 0 ≤ r) (he : r < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^k * r^n ≤ ε^n := by
  have hp := hr.trans_lt he
  filter_upwards [(tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hr hp.le) ((div_lt_one hp).mpr he)).eventually (gt_mem_nhds zero_lt_one)]
    with n (hn : (n : ℝ)^k * (r/ε)^n < 1)
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hp n)] at hn
  exact hn.le

theorem exp_decay (P : Profile) {S : Finset Nat.Primes} (hS : P.T + 20 ≤ Node.reach S)
    (M : FRep (GalS ℚ S)) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^k * (10 * Real.exp 1 / P.b)^n ≤ (0.9 : ℝ)^n ∧
      ∀ (C : P4.Context) (J : Finset ℝ), J.card = n → ↑J ⊆ C.model.axes →
      ∀ D : Sheet C, (∀ x ∈ J, D.width x = P.b) →
        (∀ i : ℤ, i ≤ n - 4 → FinLen (principal M D J i)) ∧
        |truncated M D J| ≤ (n : ℝ)^k * (10 * Real.exp 1 / P.b)^n := by
  obtain ⟨g,hg⟩ := bound P hS M
  obtain ⟨k,hk⟩ := power g
  use k
  have := P.b_pos
  have hr : 10 * Real.exp 1 / P.b < 0.9 := by
    rw [div_lt_iff₀ this]
    linarith [Real.exp_one_lt_d9, P.b_ge, P.T_ge]
  filter_upwards [hk, absorb k (by positivity) hr, eventually_ge_atTop 1000000]
    with n h₁ h₂ h₃
  refine ⟨h₂, ?_⟩
  rintro C J rfl sub D w
  obtain ⟨fin, le⟩ := hg C ⟨P,J,h₃⟩ rfl sub D w
  exact ⟨fin, le.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))⟩

/-- Convenient form, explicit sum. -/
theorem fixed_decay (P : Profile) {S : Finset Nat.Primes} (hS : P.T + 20 ≤ Node.reach S)
    (M : FRep (GalS ℚ S)) (C : P4.Context) {ε : ℝ} (he : 10 * Real.exp 1 / P.b < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (J : Finset ℝ), J.card = n → (J : Set ℝ) ⊆ C.model.axes →
      ∀ D : Sheet C, (∀ x ∈ J, D.width x = P.b) →
        |∑ i ∈ Finset.range (n - 3), (-1 : ℝ)^i *
            (flen ((((rational S).M M).complexYC .f D J).homology i) / D.volume)| ≤ ε^n := by
  obtain ⟨k,h⟩ := exp_decay P hS M
  have := P.b_pos
  filter_upwards [h, absorb k (by positivity) he] with n h₁ h₂
  rintro J rfl sub D w
  exact (h₁.2 C J rfl sub D w).2.trans h₂

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
