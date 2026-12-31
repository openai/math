module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Path
public import OAI.NumberTheory.Langlands.MorMetric
import Mathlib.Analysis.Normed.Group.Uniform

/-! Replacing a gate in a path. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {N I D : Ac.{0}} [Tensor N] [Tensor I]
  {i : TFun N I} {U V X Y : N} {w : N → D}

namespace Path

@[expose] def cost (s : Path i U V X Y) : ℝ :=
  Path.rec (motive := fun _ _ _ => ℝ) (fun _ => 0) 1
    (fun _ _ x y => x+y) (fun _ _ x y => x+y) s

theorem cost_nonneg (s : Path i U V X Y) : 0 ≤ s.cost := by
  induction s with
  | act => exact le_refl (0:ℝ)
  | gate => exact zero_le_one
  | add _ _ x y => exact add_nonneg x y
  | seq _ _ x y => exact add_nonneg x y

end Path

variable [Abel D] [Measured D] {ι : Type} [Fintype ι]

structure Cheap (a b : Program i U V w) (ε : ℝ) : Prop where
  act {X Y : N} (f : Mor (i X) (i Y)) : a.act f = b.act f
  gate : dist a.gate b.gate ≤ ε

namespace Cheap
variable {ε : ℝ} {a b : Program i U V w}

theorem eval (h : Cheap a b ε) (s : Path i U V X Y) :
    dist (a.eval s) (b.eval s) ≤ s.cost * ε := by
  induction s with
  | act f =>
      change dist (a.act f) (b.act f) ≤ 0 * _
      simp [h.act]
  | gate =>
      change _ ≤ 1 * _
      rw [one_mul]
      exact h.gate

  | add p q hp hq =>
      change _ ≤ (p.cost + q.cost) * _
      rw [add_mul,Program.eval_add,Program.eval_add]
      exact (dist_add_add_le ..).trans (add_le_add hp hq)
  | seq p q hp hq =>
      change _ ≤ (p.cost + q.cost) * _
      rw [add_mul,Program.eval_seq,Program.eval_seq]
      exact (Mor.dist_seq ..).trans (add_le_add hp hq)

theorem row (h : Cheap a b ε) (p : ι → Path i U V X Y)
    {Z : D} (f : ι → Mor Z (w X)) :
    dist (∑ j, f j ≫ₐ a.eval (p j)) (∑ j, f j ≫ₐ b.eval (p j)) ≤
      (∑ j, (p j).cost) * ε := by
  rw [Finset.sum_mul]
  exact dist_sum_sum_le_of_le _ fun j _ => (Mor.dist_seq_right ..).trans (h.eval _)

end Cheap

theorem rk_diff {A B : D} (f g : Mor A B) :
    |(len D).rk f - (len D).rk g| ≤ dist f g := by
  rw [← Mor.norm_eq, ← Mor.norm_eq, ← Real.dist_eq]
  exact dist_norm_norm_le _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
