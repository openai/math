module

public import OAI.NumberTheory.ABC.Basic

/-!
# The inputs at the rational end of the proof

This file fixes notation for classical abc triples and for a minimal set of
parameters used in the finite list argument (§4). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

/-- A primitive abc triple, with the smaller summand first. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  apos : 0 < a
  ab : a ≤ b
  add : a + b = c
  cop : a.Coprime b

namespace Triple
variable (t : Triple)

/-- Enumerate the entries from 0. -/
def val : Fin 3 → ℕ := ![t.a, t.b, t.c]

/-- Logarithmic height -/
def H : ℝ := Real.log t.c

/-- Log of the radical of the triple -/
def R : ℝ := Real.log (radical (t.a * t.b * t.c))

theorem bpos : 0 < t.b := t.apos.trans_le t.ab
theorem bc : t.b < t.c := by rw [← t.add]; exact Nat.lt_add_of_pos_left t.apos
theorem cpos : 0 < t.c := t.bpos.trans t.bc
theorem one_lt_c : 1 < t.c := lt_of_le_of_lt t.bpos t.bc
theorem H_pos : 0 < t.H := Real.log_pos (by exact_mod_cast t.one_lt_c)
end Triple

/-- Shared §4 scales. `eps` denotes ε in the auxiliary estimates, i.e.
η / 100 where η is the assumed defect in the radical.
`s` is the Witt length and `k` controls the number of digits. -/
structure Param where
  eps : ℝ
  s : ℕ
  k : ℕ
  epos : 0 < eps
  ele : eps ≤ 1 / 100
  sbig : 40 ≤ eps * Real.log s
  klim : (s : ℝ) ^ 10 ≤ k

namespace Param
variable (P : Param)

/-- Fractional agreement radius -/
def rho : ℝ := 1 / (P.s : ℝ) ^ 3

/-- Cutoff used in grouping prime powers -/
def E : ℕ := ⌈3 / P.eps⌉₊

/-- An exceptional triple above the initial height threshold -/
def Bad (t : Triple) : Prop :=
  (P.k : ℝ) ^ 3 ≤ t.H ∧ t.R ≤ (1 - 100 * P.eps) * t.H

end Param

end OAI.NumberTheory.ABC.Rational
