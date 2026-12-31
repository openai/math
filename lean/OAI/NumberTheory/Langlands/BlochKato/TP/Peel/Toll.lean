module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# AV Peel: stage toll budget

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped NNReal
open Real

/-- Numerical parameters of a peeling step. We account additively
in log-radius and entropy. Carry comes in at radius exp r and cost c.
Each use of the packing or unary reclaim service is allowed the
entropy "pay" (in return, loses up to C t in log-radius). At most
"many" new contributions. Overheads in totals: also servicing the
carry and reclaiming once or twice, plus taking sums. -/
structure Toll where
  r : ℝ
  c : ℝ
  pay : ℝ
  tick : ℝ
  many : ℝ

namespace Toll

variable (p : Toll)

def total := p.c + (p.many + 3)*p.pay

def out (C : ℝ) := p.r + 3*(C*p.tick) + 2

/-- Log-radius allowed for individual inputs at this step. -/
def room := p.r - 2*p.many

structure Fair : Prop where
  room : 0 ≤ p.room
  c : 0 ≤ p.c
  pay : 0 ≤ p.pay
  many : 1 ≤ p.many
  tick : 1 ≤ p.tick

variable {p} (h : p.Fair)
include h

lemma Fair.ok : 2 ≤ exp p.tick :=
  (show (2:ℝ) ≤ exp 1 from by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1).trans
    (exp_le_exp.mpr h.tick)

lemma Fair.tick_nn : 0 ≤ p.tick := zero_le_one.trans h.tick

lemma Fair.space : p.room ≤ p.r := sub_le_self _ (by linarith only [h.many])

lemma Fair.r : 0 ≤ p.r := h.room.trans h.space

end Toll

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
