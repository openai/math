module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Band bisection of fixed cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}

namespace Pair

variable {t : Tape P L} (h : Pair X Y Z) (ht : t.Valid)
include h ht

lemma rank (u) : (t.S X u).rank = (t.S Y u).rank + (t.S Z u).rank := by
  rw [ht.rankS, ht.rankS, ht.rankS, h.mass, mul_add]

variable [SplitAPI] [Ambient R] [IsDense R]

local notation:max "ry" => t.resG X Y u
local notation:max "rz" => t.resG X Z u

private lemma cost {U} (hU : t.Fixed X u U) :
    rk U = rk ((ry).push U) + rk ((rz).push U) +
      rk (U ⊓ ((rz).ker ⊓ (ry).ker)) := by
  rw [← SplitAPI.split ht h.left h.right h.sep hU, rk_push, rk_push,
    gap, gap, inf_assoc]
  ring

lemma fixed {U} (hU : t.Fixed X u U) :
    rk U = rk ((ry).push U) + rk ((rz).push U) := by
  have g := h.cost ht ((EfficiencyAPI.fixed ht).top X u)
  rw [Mor.push_top,Mor.push_top,(ht.resG_epic h.left u).range,(ht.resG_epic h.right u).range,
    top_inf_eq] at g
  have r : rk (⊤ : (t.S X u).Cut) = rk (⊤ : (t.S Y u).Cut) + rk (⊤ : (t.S Z u).Cut) := by
    rw [Sb.rk_top,Sb.rk_top,Sb.rk_top]
    exact h.rank ht u
  have bot : (rz).ker ⊓ (ry).ker = ⊥ := by
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [Sb.rk_bot]
    linarith only [g,r]
  rw [h.cost ht hU, bot, inf_bot_eq, Sb.rk_bot, add_zero]

lemma cogap {U} (hU : t.Fixed X u U) :
    gap ⊤ U = gap ⊤ ((ry).push U) + gap ⊤ ((rz).push U) := by
  simp only [gap, top_inf_eq, Sb.rk_top]
  rw [h.fixed ht hU]
  change (t.S X u).rank - _ = (t.S Y u).rank - _ + ((t.S Z u).rank - _)
  rw [h.rank ht u]
  ring

end Pair

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
