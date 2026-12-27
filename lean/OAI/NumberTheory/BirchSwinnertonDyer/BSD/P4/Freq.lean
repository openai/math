module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import Mathlib.MeasureTheory.Function.SimpleFunc

/-! Fundamental phase frequencies, in logarithmic coordinates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P3 MeasureTheory

variable {p : Nat.Primes}

/-- The log physical frequency corresponding to exponent j. -/
def freqVal (θ : Phase p) (j : ℤ) : ℝ := j * Phase.period p - θ.time

variable (p) (c : ℝ) (θ : Phase p)

/-- Round up to a frequency on each phase. -/
def freq : SimpleFunc (Phase p) ℤ where
  toFun θ := ⌈(c + θ.time) / Phase.period p⌉
  measurableSet_fiber' := by
    have h : Measurable (fun θ : Phase p ↦ ⌈(c + θ.time) / Phase.period p⌉) :=
      Int.ceil_mono.measurable.comp ((measurable_const.add Phase.measurable_time).div_const _)
    exact fun _ ↦ h (measurableSet_singleton _)
  finite_range' := by
    refine (Set.finite_Icc ⌈c / Phase.period p⌉ ⌈(c + Phase.period p) / Phase.period p⌉).subset ?_
    rintro _ ⟨θ,rfl⟩
    constructor
    · exact Int.ceil_mono (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right θ.time_mem.1) (Phase.period_pos p).le)
    · exact Int.ceil_mono (div_le_div_of_nonneg_right
        (add_le_add le_rfl θ.time_mem.2.le) (Phase.period_pos p).le)

variable {p c} {j : ℤ}

lemma freq_apply (c : ℝ) :
    freq p c θ = ⌈(c + θ.time) / Phase.period p⌉ := rfl

lemma freq_apply_le : freq p c θ ≤ j ↔ c ≤ freqVal θ j := by
  rw [freq_apply, Int.ceil_le, div_le_iff₀ (Phase.period_pos p), freqVal, le_sub_iff_add_le]

lemma lt_freq_apply : j < freq p c θ ↔ freqVal θ j < c := by
  rw [← not_le, freq_apply_le, not_le]

lemma freq_apply_eq : freq p c θ = j ↔ freqVal θ j ∈ Set.Ico c (c + Phase.period p) := by
  rw [freq_apply, Int.ceil_eq_iff, lt_div_iff₀ (Phase.period_pos p),
    div_le_iff₀ (Phase.period_pos p), sub_mul, one_mul, Set.mem_Ico, freqVal]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

lemma freqVal_mem (c) :
    freqVal θ (freq p c θ) ∈ Set.Ico c (c + Phase.period p) :=
  (freq_apply_eq θ).mp rfl

lemma freq_freqVal (j) : freq p (freqVal θ j) θ = j := by
  rw [freq_apply_eq]; exact ⟨le_rfl, lt_add_of_pos_right _ (Phase.period_pos p)⟩

lemma freq_mono {c c' : ℝ} (le : c ≤ c') : freq p c θ ≤ freq p c' θ :=
  (freq_apply_le θ).mpr (le.trans (freqVal_mem θ c').1)

lemma freqVal_add (j k : ℤ) : freqVal θ (j+k) = freqVal θ j + k * Phase.period p := by
  simp only [freqVal, Int.cast_add]
  ring

lemma freq_add (c : ℝ) (j : ℤ) :
    freq p (c + j * Phase.period p) θ = freq p c θ + j := by
  rw [freq_apply, freq_apply, add_right_comm, add_div,
    mul_div_cancel_right₀ _ (Phase.period_pos p).ne', Int.ceil_add_intCast]

lemma freq_add_period (c : ℝ) :
    freq p (c + Phase.period p) θ = freq p c θ + 1 := by
  simpa using freq_add θ c 1

lemma ae_time_pos (p) : ∀ᵐ θ : Phase p, 0 < θ.time := by
  have h : ∀ᵐ x : ℝ ∂(Phase.uniform p 0), x ≠ 0 := by
    simp [ae_iff]
  filter_upwards [Phase.measurePreserving_time.quasiMeasurePreserving.ae h] with θ hθ
  exact θ.time_mem.1.lt_of_ne hθ.symm

lemma ae_freq_mul_period (p) (j : ℤ) :
    ∀ᵐ θ : Phase p, freq p (j * Phase.period p) θ = j + 1 := by
  filter_upwards [ae_time_pos p] with θ hθ
  rw [freq_apply_eq]
  simp only [freqVal, Int.cast_add, Int.cast_one, Set.mem_Ico]
  constructor <;> linarith [θ.time_mem.2]

lemma exp_freqVal (j : ℤ) :
    Real.exp (freqVal θ j) = (p : ℝ)^j / Real.exp θ.time := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  rw [freqVal, Real.exp_sub, Phase.period, ← Real.log_zpow, Real.exp_log (zpow_pos hp _)]

/-- Leg exponents in a band (empty when reversed). -/
def freqs (p : Nat.Primes) (a b : ℝ) : SimpleFunc (Phase p) (Finset ℤ) :=
  ((freq p a).pair (freq p b)).map fun k ↦ Finset.Ico k.1 k.2

lemma freqs_apply (a b) : freqs p a b θ = Finset.Ico (freq p a θ) (freq p b θ) := rfl

lemma mem_freqs {a b} : j ∈ freqs p a b θ ↔ freqVal θ j ∈ Set.Ico a b := by
  rw [freqs_apply, Finset.mem_Ico, freq_apply_le, lt_freq_apply, Set.mem_Ico]

lemma freqs_subsingleton {a b} (narrow : b - a ≤ Phase.period p) :
    freqs p a b θ ⊆ {freq p a θ} := by
  intro j hj
  rw [Finset.mem_singleton, eq_comm, freq_apply_eq]
  rw [mem_freqs] at hj
  exact ⟨hj.1, hj.2.trans_le (by linarith)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
