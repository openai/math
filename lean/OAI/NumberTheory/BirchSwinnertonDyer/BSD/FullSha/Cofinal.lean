module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic
import Mathlib.NumberTheory.Bertrand

/-!
Cofinality and prime choices for matching FullSha stages to the seed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
open Filter

theorem Stage.exists_prime {k} (s : Stage k) :
    ∃ p : Nat.Primes, s.P ≤ Real.log p ∧ Real.log p ≤ s.P + 1 := by
  have hn : 0 < ⌊Real.exp s.P⌋₊ := Nat.floor_pos.mpr <|
    Real.one_le_exp s.P_pos.le
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.bertrand _ hn.ne'
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  refine ⟨⟨p, hp⟩, (Real.le_log_iff_exp_le hp0).mpr ?_,
    (Real.log_le_iff_le_exp hp0).mpr ?_⟩
  · exact ((Nat.floor_lt (Real.exp_pos _).le).mp hlo).le
  · rw [Real.exp_add, mul_comm]
    have h : (2 : ℝ) ≤ Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    calc
      _ ≤ 2 * (⌊Real.exp s.P⌋₊ : ℝ) := by exact_mod_cast hhi
      _ ≤ _ := mul_le_mul h (Nat.floor_le (by positivity)) (by positivity) (by positivity)

namespace Knob
variable (k : Knob)

theorem eventually_prime (S : Finset Nat.Primes) :
    ∀ᶠ s in k.life, ∃ p : Nat.Primes, p ∉ S ∧
      s.P ≤ Real.log p ∧ Real.log p ≤ s.P + 1 := by
  have h : ∀ᶠ s in k.life, ∀ p ∈ S, Real.log p < s.P := by
    rw [eventually_all_finset]
    exact fun _ _ => k.tendsto_P.eventually (eventually_gt_atTop _)
  filter_upwards [h] with s hs
  obtain ⟨p, hlo, hhi⟩ := s.exists_prime
  exact ⟨p, fun hmem => (hs p hmem).not_ge hlo, hlo, hhi⟩

end Knob

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
