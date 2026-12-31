module

public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cost of a depth scalar
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac
open LatticeModifications

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}] [A.Central]

theorem tick_cost {d e : {x : ℝ // 0 < x}} (h : d ≤ e) (X : A.armor.B.N) :
    (A.armor.eye e).cost (A.armor.B.F.map (A.tick d X)) =
      (1 - (d : ℝ) / e) * A.armor.B.rank X := by
  have H := (len _).ker_add_rk (A.reduce h X)
  rw [A.ker_reduce, Length.rk_epic _ (A.reduce_epic h X), Bench.Eye.len_eval] at H
  have G := A.broaden_len h ((A.armor.eye d).eval X)
  rw [Bench.Eye.len_eval] at G
  have scale (i) : (A.armor.eye i).scale = 1 := A.armor.scale _
  rw [scale, one_mul] at H G
  rw [Bench.Eye.cost, Bench.Eye.map_passive, eval_tick, scale, div_one,
    sub_mul, one_mul, eq_sub_iff_add_eq]
  conv_lhs =>
    rhs
    rw [← G, ← mul_assoc, div_mul_div_cancel₀ e.2.ne', div_self d.2.ne', one_mul]
  exact H

end OAI.NumberTheory.Langlands.Cloud
