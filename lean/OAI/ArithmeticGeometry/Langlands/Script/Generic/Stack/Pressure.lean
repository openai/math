module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.GainStep
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack.StackRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Curve.Pump
import Mathlib.Tactic.FieldSimp

/-!
# Stacking reduces kernel fraction
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open scoped NumberTheory.Langlands.Ac Scalar
open NumberTheory.Langlands.ED

namespace Stack

open NumberTheory.Langlands

/-- A threshold uniform in the stack. -/
def Pressure (ε L : ℝ) : Prop :=
  ∀ {C : Ac.{0}} [Tensor C] [Scalar C] [TensorScalar C]
    [Abel C] [Measured C] [TensorMeasured C]
    {R : Type} [CommRing R] [Algebra K0 R]
    {B X Y D : C} (_ : 0 < len C (bip X Y))
    {r : Rep R B} {a : Leg B X Y} {m : Mor X D}
    (_ : Bounce r a m) (Z : C) (_ : 0 < len C Z) (n : ℕ),
    L * len C (bip X Y) ≤ (n:ℝ) * (len C).rk m →
      (len C).sb (run Z n a).ker ≤ ε * len C (box X Y Z n ⊗ₒ B)

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]

private def curve {B : C} (p : Mor B B) (hb : 0 < len C B) : Curve where
  r i := (len C).rk (p^i) / len C B
  nonneg _ := div_nonneg ((len C).rk_nonneg _) hb.le
  le _ := (div_le_one hb).mpr ((len C).rk_le_src _)
  zero := by rw [pow_zero, show (1 : Mor B B) = aid B from rfl, (len C).rk_aid, div_self hb.ne']
  slope k := by
    rw [← mul_div_assoc, ← sub_div, ← add_div, ← primitive_pow]
    exact div_nonneg ((len C).rk_nonneg _) hb.le

private theorem norm {a b c d w m z : ℝ} (hw : 0 < w) (hz : 0 < z)
    (h : w * b + m * (a - 2*b + c) ≤ d) :
    m / w * (a/z - 2 * (b/z) + c/z) ≤ d/(w*z) - b/z := by
  field_simp
  linarith

omit [Tensor C] in
private theorem kernel {ε : ℝ} {B : C} (p : Mor B B) (hb : 0 < len C B)
    (h : 1 - (curve p hb).r 1 ≤ ε) :
    (len C).sb p.ker ≤ ε * len C B := by
  change 1 - (len C).rk (p^1) / len C B ≤ ε at h
  rw [pow_one, one_sub_div hb.ne', ← (len C).ker_add_rk p] at h

  rw [add_sub_cancel_right, (len C).ker_add_rk, div_le_iff₀ hb] at h
  exact h

theorem pump (ε : ℝ) (he : 0 < ε) : ∃ L > 0, Pressure ε L := by
  obtain ⟨L,hL,h⟩ := Curve.pump ε he
  refine ⟨L,hL,?_⟩
  intro C _ _ _ _ _ _ R _ _ B X Y D hw r a m bounce Z hz n hn
  rcases ((len C).nonneg B).eq_or_lt with zero | hb
  · exact ((len C).sb_le _).trans (by rw [len_tObj, ← zero, mul_zero, mul_zero])
  have pos (i : ℕ) : 0 < len C (box X Y Z i ⊗ₒ B) := by
    rw [len_tObj, size]
    positivity
  let weight := (len C).rk m / len C (bip X Y)
  have hp : 0 ≤ weight := div_nonneg ((len C).rk_nonneg _) hw.le
  refine kernel _ (pos n) (h (fun i => curve (run Z i a) (pos i)) weight hp ?_ n
    (by dsimp only [weight]; rw [← mul_div_assoc]; exact (le_div_iff₀ hw).mpr hn))
  intro i k
  simp only [curve]
  have size' : len C (box X Y Z (i+1) ⊗ₒ B) =
      len C (bip X Y) * len C (box X Y Z i ⊗ₒ B) := by
    simp only [len_tObj, size, pow_succ', mul_assoc]
  rw [size']
  exact norm hw (pos i)
    (gain_step bounce (run Z i a) (own _ _ bounce.1.own) k)

end Stack

end OAI.ArithmeticGeometry.Langlands.Script.Generic
