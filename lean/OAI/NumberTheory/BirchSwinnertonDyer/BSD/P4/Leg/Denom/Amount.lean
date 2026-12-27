module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Repay
import Mathlib.NumberTheory.Chebyshev

/-!
# Interval denominators

See Denom. All interval endpoints in logs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Denom

open Real

def Enough (z : ℕ) (a b c d : ℝ) (m n : ℕ) : Prop :=
  ∀ (p : Nat.Primes) (x : ℝ), x ∈ Set.Ico a b →
    ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h ∧ x + h * log p ∈ Set.Ico c d) →
      (p.val ^ S.card)^(m*n) ∣ z

/-- Coarse denominator from a bound D on combined log-span. -/
def sweep (D : ℝ) (m n : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊exp D⌋₊).lcm id) ^ (m*n)

lemma sweep_pos (D : ℝ) (m n : ℕ) : 0 < sweep D m n :=
  pow_pos (Nat.lcmUpto_pos _) _


lemma sweep_enough {a b c d D : ℝ} (h : d - a ≤ D) (m n : ℕ) :
    Enough (sweep D m n) a b c d m n := by
  intro p x hx S hs
  unfold sweep
  refine pow_dvd_pow_of_dvd ?_ _
  obtain rfl|hne := S.eq_empty_or_nonempty
  · simp
  have le : S.card ≤ S.max' hne := by
    have := Finset.card_le_card (show S ⊆ Finset.Ioc 0 (S.max' hne) from fun i hi =>
      Finset.mem_Ioc.mpr ⟨(hs i hi).1, S.le_max' i hi⟩)
    simpa using this
  refine (pow_dvd_pow p.val le).trans ?_
  refine Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨pow_pos p.prop.pos _, ?_⟩)
  apply Nat.le_floor
  rw [Nat.cast_pow, ← exp_log (show (0 : ℝ) < p.val from by exact_mod_cast p.prop.pos),
    ← Real.exp_nat_mul, exp_le_exp]
  specialize hs _ (S.max'_mem hne)
  linarith [hx.1, hs.2.2]

lemma sweep_bound (D : ℝ) (m n : ℕ) :
    (sweep D m n : ℝ) ≤ exp ((m*n*(log 4 + 4))*exp D) := by
  rw [← log_le_iff_le_exp (by exact_mod_cast sweep_pos D m n)]
  change log ↑(Nat.lcmUpto _ ^ _) ≤ _
  rw [Nat.cast_pow, log_pow, Nat.cast_mul, ← Chebyshev.psi_eq_log_lcmUpto]
  grw [Chebyshev.psi_le_const_mul_self (by positivity),
    Nat.floor_le (show 0 ≤ exp D from (exp_pos D).le)]
  exact le_of_eq (by ring)


lemma narrow_enough {a b c d : ℝ} (h : d - a ≤ log 2) (m n : ℕ) :
    Enough 1 a b c d m n := by
  intro p x hx S hs
  obtain rfl|⟨i, hi⟩ := S.eq_empty_or_nonempty
  · simp
  have : log 2 ≤ i * log p := by
    have : log 2 ≤ log p := log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
    exact this.trans (le_mul_of_one_le_left
      ((log_pos (by norm_num)).le.trans this) (by exact_mod_cast (hs i hi).1))
  linarith [hx.1, (hs i hi).2.2]

/-- Pin denominator for leg multiplicity m. -/
def pin (p : Nat.Primes) (a b : ℝ) (m : ℕ) (s : ℝ) : ℕ :=
  (p.val ^ repay p a b s) ^ m

lemma pin_pos (p : Nat.Primes) (a b : ℝ) (m : ℕ) (s : ℝ) : 0 < pin p a b m s :=
  pow_pos (pow_pos p.prop.pos _) _

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound in
lemma pin_bound (p : Nat.Primes) (a b : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, (pin p a b m s : ℝ) ≤ exp (C * (1 + |s|)) := by
  obtain ⟨C,hC,h⟩ := ((lin_repay p a b (Lin.refl id)).mul_const (log p)).const_mul (m : ℝ)
  refine ⟨C, fun s => ?_⟩
  rw [← log_le_iff_le_exp (by exact_mod_cast pin_pos p a b m s), pin]
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  exact (le_abs_self _).trans (h s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Denom
