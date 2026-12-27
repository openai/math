module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Bertrand


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real Filter

namespace BSD.P5


/-- Bertrand gives the auxiliary prime (upper log bound used only for positive horizon). -/
theorem exists_auxPrime (T : ℕ) :
    ∃ p : Nat.Primes, 150 * (T : ℝ) ≤ log p ∧ (0 < T → log p ≤ 160 * (T : ℝ)) := by
  have h := Nat.floor_pos.mpr (one_le_exp (by positivity : (0:ℝ) ≤ 150 * T))
  obtain ⟨p, hp, hp₁, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul _ h.ne'
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨⟨p, hp⟩, (le_log_iff_exp_le hpos).2 (Nat.lt_of_floor_lt hp₁).le, fun hT =>
    (log_le_iff_le_exp hpos).2 ?_⟩
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  rw [show 160 * (T : ℝ) = 10 * T + 150 * T by ring, exp_add]
  calc (p : ℝ) ≤ 2 * (⌊exp (150 * (T : ℝ))⌋₊ : ℝ) := by exact_mod_cast hp₂
       _ ≤ _ := by
        gcongr
        · linarith [add_one_le_exp (10 * (T : ℝ))]
        · exact Nat.floor_le (exp_pos _).le

/-- The auxiliary prime p†, with log in [150T,160T] when T>0. -/
def auxPrime (T : ℕ) : Nat.Primes := (exists_auxPrime T).choose

theorem le_log_auxPrime (T : ℕ) :
    150 * (T : ℝ) ≤ log (auxPrime T) := (exists_auxPrime T).choose_spec.1

theorem log_auxPrime_le {T : ℕ} (h : 0 < T) :
    log (auxPrime T) ≤ 160 * (T : ℝ) := (exists_auxPrime T).choose_spec.2 h

/-- Enlarge an initial set of punctures by all primes of log at most 100T
and one auxiliary prime (larger when T>0). -/
def punctures (S₀ : Finset Nat.Primes) (T : ℕ) : Finset Nat.Primes :=
  S₀ ∪ insert (auxPrime T)
    ((Finset.range (⌊exp (100 * (T : ℝ))⌋₊ + 1)).preimage
      (fun p : Nat.Primes => (p : ℕ)) (fun _ _ _ _ => Subtype.ext))

theorem mem_punctures {S₀ : Finset Nat.Primes} {T : ℕ} {p : Nat.Primes} :
    p ∈ punctures S₀ T ↔
      p ∈ S₀ ∨ p = auxPrime T ∨ log p ≤ 100 * (T : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  rw [punctures, Finset.mem_union, Finset.mem_insert, Finset.mem_preimage, Finset.mem_range,
    Nat.lt_succ_iff, Nat.le_floor_iff (exp_pos _).le, log_le_iff_le_exp hp]

theorem subset_punctures (S₀ : Finset Nat.Primes) (T : ℕ) :
    S₀ ⊆ punctures S₀ T :=
  fun _ hp => mem_punctures.2 (.inl hp)

theorem auxPrime_mem_punctures (S₀ : Finset Nat.Primes) (T : ℕ) :
    auxPrime T ∈ punctures S₀ T :=
  mem_punctures.2 (.inr (.inl rfl))

theorem mem_punctures_of_le (S₀ : Finset Nat.Primes) {T : ℕ}
    {p : Nat.Primes} (h : log p ≤ 100 * (T : ℝ)) : p ∈ punctures S₀ T :=
  mem_punctures.2 (.inr (.inr h))


theorem eventually_punctures (S₀ : Finset Nat.Primes) :
    ∀ᶠ T : ℕ in atTop, (∀ p : Nat.Primes,
      p ∈ punctures S₀ T ↔ p = auxPrime T ∨ log p ≤ 100 * (T : ℝ)) ∧
      auxPrime T ∉ S₀ ∧ (∀ p ∈ punctures S₀ T, log p ≤ 160 * (T : ℝ)) := by
  have h₀ : ∀ᶠ T : ℕ in atTop, ∀ p ∈ S₀, log p ≤ 100 * (T : ℝ) := by
    rw [Finset.eventually_all]
    intro p _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log p))]
      with T h
    exact le_trans h (by linarith [(Nat.cast_nonneg (α := ℝ) T)])
  filter_upwards [h₀, eventually_gt_atTop 0] with T h hT
  have he (p : Nat.Primes) :
      p ∈ punctures S₀ T ↔ p = auxPrime T ∨ log p ≤ 100 * (T : ℝ) :=
    mem_punctures.trans ⟨fun h' => h'.elim (fun hp => .inr (h p hp)) id, Or.inr⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨he, fun hp => ?_, fun p hp => ?_⟩
  · linarith [h _ hp, le_log_auxPrime T]
  · rcases (he p).1 hp with rfl | hp'
    · exact log_auxPrime_le hT
    · linarith

end BSD.P5

end OAI.NumberTheory.BirchSwinnertonDyer
