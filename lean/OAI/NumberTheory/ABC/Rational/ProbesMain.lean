module

public import OAI.NumberTheory.ABC.Rational.Probe
public import OAI.NumberTheory.ABC.Rational.ProbesRecord
import OAI.NumberTheory.ABC.Rational.ProbesArch
import OAI.NumberTheory.ABC.Rational.ProbesDivisor
import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
# Saving and proof of the probe lemma

Putting together §§4.2–3: the three blocks gain at disjoint prime
sets. Their log divisibility gains outweigh even the cost at infinity
of the first block, with the first entry cancelling out — regardless
of how close it might be to one.

Guide to implementation of the probe lemma:

* `Grouping`: bounded-exponent factorization
* `Digits`: writing naturals in a base, and recovering by a polynomial
* `Bounds`: generic archimedean bounds via coefficient 1-norm
* `Divisor`: generic divisibility bounds
* `Codes`: the forms from digit counts
* `Dimensions`: growth in T, and aspect bound independent of T
* `Record`: encoding by a point
* `Arch`: specialized archimedean bounds, including first-block improvement
* Here: cancellation estimate and assembly

As compared with the paper, we pad the digit lists to use axes
of a fixed shape. Also our number of actual digits used per factor
can be slightly larger than the paper's (divide log size by H/k
rather than log base before flooring; still within budget).
Constants are conservative; we use the same formulas for divisibility
powers, with our parameters.
See the code and comments in `Base` for parameter conventions.
Full column rank isn't part of the probe lemma (certification by the
polynomial matrix later gives the necessary rank).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open Real Probes

variable (t : Triple)

private lemma entries_pairwise :
    Pairwise (fun i j => (t.val i).Coprime (t.val j)) := by
  have hac : t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
  have hbc : t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact t.cop
  · exact hac
  · exact t.cop.symm
  · exact (h rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (h rfl).elim

private lemma sum_log_rad : ∑ ℓ, log (radical (t.val ℓ)) = t.R := by
  have habc : (t.a * t.b).Coprime t.c :=
    (entries_pairwise t (by decide : (0 : Fin 3) ≠ 2)).mul_left
      (entries_pairwise t (by decide : (1 : Fin 3) ≠ 2))
  rw [Fin.sum_univ_three, Triple.R, log_radical_mul habc, log_radical_mul t.cop]
  rfl

variable {t} {P : Param}

private lemma second_large (bad : P.Bad t) : t.H ≤ log t.b + P.eps * t.H := by
  calc
    _ ≤ log (t.b * 2) := by
      have hab : t.c ≤ t.b * 2 := by rw [← t.add, mul_two]; gcongr; exact t.ab
      exact log_le_log (Nat.cast_pos.mpr t.cpos) (by exact_mod_cast hab)
    _ = log t.b + log 2 := log_mul (Nat.cast_ne_zero.mpr t.bpos.ne') (by norm_num)
    _ ≤ _ := by
      have h : 100 ≤ P.eps * t.H :=
        (eps_step P t bad).trans (mul_le_mul_of_nonneg_left (step_le P t) P.epos.le)
      exact add_le_add le_rfl
        ((log_le_self (by norm_num : (0 : ℝ) ≤ 2)).trans ((by norm_num : (2 : ℝ) ≤ 100).trans h))

/-- The log of the first entry cancels. -/
private lemma gain (bad : P.Bad t) :
    (t.H + log t.a) / 2 + 5 * P.eps * t.H + 1 / P.s * t.H ≤
      ((∑ ℓ, log (t.val ℓ)) - t.R) / 2 - 12 * P.eps * t.H := by
  rw [Fin.sum_univ_three]
  change _ ≤ ((log t.a + log t.b + t.H) - t.R) / 2 - 12 * P.eps * t.H
  have hs : 1 / P.s ≤ P.eps := (div_le_iff₀ P.s_pos).mpr
    ((by norm_num : (1 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
  have hH := t.H_pos
  have hp := P.epos
  linear_combination second_large bad / 2 + bad.2 / 2 + t.H * hs +
    (63 / 2) * (mul_nonneg hp.le hH.le)

variable (r : Record P t) {T : ℕ}

private lemma per_entry (hT : P.k ^ 2 ≤ T) (ℓ) :
    T * ((log (t.val ℓ) - log (radical (t.val ℓ))) / 2 - 4 * P.eps * t.H) ≤
      log ((r.factor ℓ).divisor P.eps T (P.J T)) := by
  have hp := P.epos
  have hJ : 3 * (P.J T : ℝ) + 1 ≤ P.eps * T := by
    have j : (P.J T : ℝ) ≤ P.rho * T := Nat.floor_le (mul_nonneg P.rho_pos.le (by positivity))
    have jt : 100 ≤ P.eps * T :=
      (hundred_le_eps_mul_k P).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (k_le_T P hT)) hp.le)
    linarith only [j, jt, mul_le_mul_of_nonneg_right P.rho_le (Nat.cast_nonneg T)]
  have hE : 1 / (P.E : ℝ) ≤ 2 * P.eps := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos P))]
    have h : 3 ≤ P.eps * P.E := (div_le_iff₀' hp).mp (Nat.le_ceil _)
    linarith only [h]
  apply le_trans _ ((r.factor ℓ).log_divisor_lb hp.le hJ (entry_pos t ℓ) hE)
  gcongr
  exact entry_le t ℓ

public lemma Probes.Record.good (bad : P.Bad t) (hT : P.k ^ 2 ≤ T) :
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      ((digitForm r.c).S P.eps T (P.J T) r.z) := by
  refine ⟨r.arch_all bad (T_pos P hT), ?_, ?_⟩
  · -- Saving
    refine ⟨fun ℓ => (r.factor ℓ).divisor P.eps T (P.J T),
      fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow P.epos.le)
        ((r.factor j).divisor_dvd_pow P.epos.le) ((entries_pairwise t h).pow _ _)
    · exact fun ℓ => (r.factor ℓ).divisor_dvd_probe (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (r.arch_first bad (T_pos P hT) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le]
      apply le_trans _ (Finset.sum_le_sum (fun ℓ _ => per_entry r hT ℓ))
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, sum_log_rad, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (T : ℝ) * gain bad
  · -- Disjoint row blocks
    intro ℓ h i j k
    rw [Form.S_apply, Form.S_apply]
    split
    · next hi => rw [ite_eq_right (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]

/-- Probe lemma (§§4.2–3). -/
public theorem probeLemma : ProbeLemma := by
  intro P
  refine ⟨axis_le P, digitForm, fun c _ h => fits c h, ?_⟩
  intro t bad
  obtain ⟨r⟩ := exists_record P t
  exact ⟨r.c, r.z, r.small bad, r.eval_entry, fun _ h => r.good bad h⟩

end OAI.NumberTheory.ABC.Rational
