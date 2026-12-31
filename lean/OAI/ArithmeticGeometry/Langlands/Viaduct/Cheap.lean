module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Camera
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Cheap representatives closed under PP operations
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Filter ArithmeticIntersections
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {U : UFrame ℕ}
  {X Y : B.R.N} {x : ℕ → B.R.wires.pred X} {y : ℕ → B.R.wires.pred Y}

namespace Cheap

theorem of_lower (b : ℕ → ℝ) (hb : Tendsto b U.f (𝓝 0))
    (h : ∀ n, b n ≤ B.R.wireDeg (x n)) : Cheap U x := by
  have ne (n) : (B.R.ofN X).d (x n) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (h n)
  refine ⟨fun n => Arith.Bundle.d_ne_bot.mp (ne n),
    tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds ?_ ?_⟩
  · intro n
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal _ (ne n)]
    · exact h n
    · simp
  · exact fun n => EReal.toReal_nonpos ((B.R.neutral_ofN X).nonpos (x n))

theorem coe_deg (hx : Cheap U x) (n : ℕ) :
    ((B.R.wireDeg (x n)).toReal : EReal) = B.R.wireDeg (x n) :=
  EReal.coe_toReal ((B.R.ofN X).d_ne_top _) (Arith.Bundle.d_ne_bot.mpr (hx.rat n))

theorem top : Cheap U (fun _ => (⊤ : B.R.wires.pred X)) :=
  of_lower _ tendsto_const_nhds fun _ => by
    change (_ : EReal) ≤ (B.R.ofN X).d ⊤
    simp [(B.R.neutral_ofN X).deg]

theorem bot : Cheap U (fun _ => (⊥ : B.R.wires.pred X)) :=
  of_lower _ tendsto_const_nhds fun _ => by
    change (_ : EReal) ≤ (B.R.ofN X).d ⊥
    simp

theorem exchange (hx : Cheap U x) (hy : Cheap U y) (f : Mor X Y) :
    Cheap U (fun n => B.R.wires.map f (x n) ⊔ y n) ∧
    Cheap U (fun n => x n ⊓ B.R.wires.pre f (y n)) := by
  have hh (n) :
      B.R.wireDeg (x n) + B.R.wireDeg (y n) ≤
      B.R.wireDeg (B.R.wires.map f (x n) ⊔ y n) +
        B.R.wireDeg (x n ⊓ B.R.wires.pre f (y n)) :=
    ((B.R.ofN X).integral_map (B.R.ofN Y) f).exchange (x n) (y n)
  let b := fun n => (B.R.wireDeg (x n)).toReal + (B.R.wireDeg (y n)).toReal
  have hb : Tendsto b U.f (𝓝 0) := (add_zero (0 : ℝ)) ▸ hx.tendsto.add hy.tendsto
  constructor <;> apply of_lower b hb <;> intro n <;> unfold b <;>
    rw [EReal.coe_add, hx.coe_deg, hy.coe_deg] <;> refine (hh n).trans ?_
  · exact add_le_of_nonpos_right ((B.R.neutral_ofN X).nonpos _)
  · exact add_le_of_nonpos_left ((B.R.neutral_ofN Y).nonpos _)

theorem map (hx : Cheap U x) (f : Mor X Y) : Cheap U (fun n => B.R.wires.map f (x n)) := by
  simpa only [sup_bot_eq] using (hx.exchange bot f).1

theorem pre (hy : Cheap U y) (f : Mor X Y) : Cheap U (fun n => B.R.wires.pre f (y n)) := by
  simpa only [top_inf_eq] using (exchange top hy f).2

variable {z : ℕ → B.R.wires.pred X}

theorem sup (hx : Cheap U x) (hz : Cheap U z) : Cheap U (fun n => x n ⊔ z n) := by
  simpa only [PP.map_aid] using (hx.exchange hz (aid X)).1

theorem inf (hx : Cheap U x) (hz : Cheap U z) : Cheap U (fun n => x n ⊓ z n) := by
  simpa only [PP.pre_aid] using (hx.exchange hz (aid X)).2

theorem cyl (hx : Cheap U x) (Y : B.R.N) : Cheap U (fun n => B.R.wires.ten.cyl Y (x n)) := by
  apply of_lower (fun n => (B.R.wireDeg (x n)).toReal * B.R.wires.mass Y)
  · simpa only [zero_mul, Arith.wireDeg] using hx.tendsto.mul_const (B.R.wires.mass Y)
  intro n
  rw [EReal.coe_mul, hx.coe_deg, ← TensorPP.rect_top, B.R.wires_rect]
  refine ge_of_eq ((Arith.Bundle.d_tensor (hx.rat n) (B.R.ofN Y).rational_top).trans ?_)
  rw [Arith.Bundle.d_top, (B.R.neutral_ofN Y).deg, EReal.coe_zero, zero_mul, add_zero]
  rfl

end Cheap

end OAI.ArithmeticGeometry.Langlands.Viaduct
