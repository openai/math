module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets

/-!
# Dominating by effective nulls

Translate the fixed positive null envelope to each tail. Thus tails have tiny-mass
null majorants with bounded weights **without changing the decay rate**.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Packets

variable (P : Packets G)

def veil : Seam G := P.screen.choose

theorem veil_mem : P.veil ∈ P.null := P.screen.choose_spec.1
theorem veil_level : P.veil.Level (coarse G) := P.screen.choose_spec.2.1

theorem veil_bal (z) : exp (-cone 4 z.1.toAdd) ≤ P.veil.bal z :=
  P.screen.choose_spec.2.2 z

theorem veil_nonneg : 0 ≤ P.veil := by
  rw [← Seam.bal_le_bal, map_zero]
  exact fun z => (Real.exp_pos _).le.trans (P.veil_bal z)

theorem abs_le_veil (p : Seam G) (z) :
    |p z| ≤ p.weight 0 * P.veil z := by
  rw [p.via_bal, P.veil.via_bal, abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm (p.weight 0)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [mul_comm]
  exact (p.bound_bal z 0).trans
    (mul_le_mul_of_nonneg_right (P.veil_bal z) (p.weight_nonneg _))

theorem le_veil (p : Seam G) : p ≤ p.weight 0 • P.veil :=
  fun z => (le_abs_self _).trans (P.abs_le_veil p z)

def tail (T : ℝ) : Seam G :=
  exp (-(4*T)) • (P.veil.translate T + P.veil.translate (-T))

theorem tail_mem (T : ℝ) : P.tail T ∈ P.null :=
  P.null.smul_mem _ (P.null.add_mem (P.translate P.veil_mem _) (P.translate P.veil_mem _))

theorem tail_nonneg (T : ℝ) : 0 ≤ P.tail T := by
  have h (t) : 0 ≤ P.veil.translate t := by simpa using Seam.translate_mono t P.veil_nonneg
  exact smul_nonneg (Real.exp_pos _).le (add_nonneg (h _) (h _))

theorem tail_level (T : ℝ) : (P.tail T).Level (coarse G) :=
  ((P.veil_level.translate _).add (P.veil_level.translate _)).smul _

theorem tail_bal {T : ℝ} {z : TimeGroup G} (hz : T ≤ |z.1.toAdd|) :
    exp (-cone 4 z.1.toAdd) ≤ (P.tail T).bal z := by
  simp only [tail, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Seam.bal_translate, neg_neg]
  have h (x) : 0 ≤ P.veil.bal x := (Real.exp_pos _).le.trans (P.veil_bal x)
  rcases le_total 0 z.1.toAdd with hx | hx
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      ((P.veil_bal _).trans (le_add_of_nonneg_right (h _))) (Real.exp_pos _).le)
    rw [← Real.exp_add, advance_time]
    unfold cone
    rw [abs_of_nonneg hx] at hz ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ z.1.toAdd + -T)]
    exact le_of_eq (congrArg exp (by ring))
  · apply le_trans _ (mul_le_mul_of_nonneg_left
      ((P.veil_bal _).trans (le_add_of_nonneg_left (h _))) (Real.exp_pos _).le)
    rw [← Real.exp_add, advance_time]
    unfold cone
    rw [abs_of_nonpos hx] at hz ⊢
    rw [abs_of_nonpos (by linarith : z.1.toAdd + T ≤ 0)]
    exact le_of_eq (congrArg exp (by ring))

theorem abs_le_tail (p : Seam G) {T : ℝ} {z : TimeGroup G} (hz : T ≤ |z.1.toAdd|) :
    |p z| ≤ p.weight 0 * P.tail T z := by
  rw [p.via_bal, (P.tail T).via_bal, abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm (p.weight 0)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [mul_comm]
  exact (p.bound_bal z 0).trans
    (mul_le_mul_of_nonneg_right (P.tail_bal hz) (p.weight_nonneg _))

theorem tail_weight {T : ℝ} (hT : 0 ≤ T) (j : ℕ) :
    (P.tail T).weight j ≤ 2 * P.veil.weight j := by
  apply le_trans (Seam.weight_smul_le _ _ _)
  rw [abs_of_pos (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left ((Seam.weight_add_le _ _ _).trans
    (add_le_add (P.veil.weight_translate T j) (P.veil.weight_translate (-T) j)))
    (Real.exp_pos _).le)
  unfold cone
  rw [abs_neg, abs_of_nonneg hT, mul_add, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul, two_mul]

variable [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Both tails have tiny mass in both orientations. -/
theorem tail_masses {T : ℝ} (hT : 0 ≤ T) :
    (P.tail T).mass ≤ 2 * exp (-(7/2*T)) * P.veil.mass ∧
    (P.tail T).flip.mass ≤ 2 * exp (-(7/2*T)) * P.veil.flip.mass := by
  have h (x y : ℝ) (hy : 0 ≤ y) (hx : |x| ≤ T) :
      exp (-(4*T)) * (exp (-(x/2)) * y) ≤ exp (-(7/2*T)) * y := by
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [neg_le_abs x])) hy
  have ht : |T| ≤ T := (abs_of_nonneg hT).le
  have hn : |-T| ≤ T := by rwa [abs_neg]
  constructor
  · have ha := Seam.mass_nonneg P.veil_nonneg
    simp only [tail, map_smul, map_add, Seam.mass_translate, smul_eq_mul]
    rw [mul_add, mul_assoc 2, two_mul]
    exact add_le_add (h _ _ ha ht) (h _ _ ha hn)
  · have ha := Seam.mass_nonneg (Seam.flip_nonneg.mpr P.veil_nonneg)
    simp only [tail, map_smul, map_add, Seam.flip_translate, neg_neg, Seam.mass_translate,
      smul_eq_mul]
    rw [mul_add, mul_assoc 2, two_mul]
    exact add_le_add (h _ _ ha hn) (h _ _ ha ht)

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
