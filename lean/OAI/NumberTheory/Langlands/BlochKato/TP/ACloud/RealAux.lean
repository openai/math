module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Round
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Thermal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Algebra of rounding limits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

def act (a : ℝ) (x : A.tame) : A.tame := (A.round_tame a x).choose

theorem act_spec (a : ℝ) (x : A.tame) : A.Round a x (A.act a x) :=
  (A.round_tame a x).choose_spec

private theorem approx (a : ℝ) (x : A.tame) {i j : ℤ → ℤ} {C : ℝ}
    (h : ∀ k, |(i k:ℝ)*a - j k| ≤ C) :
    A.Thermal (fun k => i k • (A.act a x:X) - j k • (x:X)) := by
  intro c hc
  obtain ⟨r,w⟩ := x.property c hc
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact ⟨n*r,fun k => (A.act_spec _ _ _ _ _ ((h k).trans_lt (by simpa using hn)) _).trans w⟩

private def f (a : ℝ) (k : ℤ) := ⌊k*a⌋

private theorem err (a : ℝ) (k : ℤ) : |k*a - f a k| ≤ 1 := by
  unfold f
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one ((k:ℝ)*a)]

theorem act_add (a : ℝ) (x y : A.tame) : A.act a (x+y) = A.act a x + A.act a y := by
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply A.eq_zero_thermal
  convert (A.approx a (x+y) (err a)).sub
    ((A.approx a x (err a)).add (A.approx a y (err a))) using 1
  funext k
  simp [smul_sub]
  abel

theorem add_act (a b : ℝ) (x : A.tame) : A.act (a+b) x = A.act a x + A.act b x := by
  have h (k : ℤ) : |(k:ℝ)*(a+b) - ((f a k + f b k : ℤ):ℝ)| ≤ 1+1 := by
    rw [mul_add, Int.cast_add, add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (err ..) (err ..))
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply A.eq_zero_thermal
  convert (A.approx (a+b) x h).sub
    ((A.approx a x (err a)).add (A.approx b x (err b))) using 1
  funext k
  simp [smul_sub, add_smul]
  abel

theorem mul_act (a b : ℝ) (x : A.tame) : A.act (a*b) x = A.act a (A.act b x) := by
  have h (k : ℤ) : |(k:ℝ)*(a*b) - f b (f a k)| ≤ 1*|b|+1 := by
    rw [← mul_assoc, ← sub_add_sub_cancel _ ((f a k:ℝ)*b), ← sub_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (err ..) (abs_nonneg _)) (err ..)
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply A.eq_zero_thermal
  convert (A.approx (a*b) x h).sub
    ((A.approx a (A.act b x) (err a)).add
      (A.approx b x (fun k => err b (f a k)))) using 1
  funext k
  rw [smul_sub]
  abel

theorem one_act (x : A.tame) : A.act 1 x = x := by
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply A.eq_zero_thermal
  simp only [smul_sub]
  exact A.approx 1 x (C := 0) (fun _ => by simp)

variable {Y : Type} [AddCommGroup Y] [Module E.R Y] (B : ACloud E Y)

theorem map_act (g : A.tame →ₗ[E.R] B.tame) (a : ℝ) (x : A.tame) :
    g (A.act a x) = B.act a (g x) := by
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply B.eq_zero_thermal
  convert (A.map_thermal B g (fun k : ℤ => k • A.act a x - f a k • x)
      (A.approx a x (err a))).sub
    (B.approx a (g x) (err a)) using 1
  funext k
  simp [smul_sub]

theorem smul_act (m : E.M) (a : ℝ) (x : A.tame) :
    E.of m • A.act a x = A.act a (E.of m • x) := by
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply A.eq_zero_thermal
  convert ((A.approx a x (err a)).smul m).sub
    (A.approx a (E.of m • x) (err a)) using 1
  funext k
  simp [smul_sub, smul_comm m]
  symm
  exact sub_sub_sub_cancel_right _ _ _

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
