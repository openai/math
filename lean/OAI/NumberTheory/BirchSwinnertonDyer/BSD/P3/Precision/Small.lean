module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Rate

/-!
# Inverses via small perturbations on As

If each error endomorphism at precision n has cost o(1) to impose,
say, log radius −1, then in asymptotic precision identity minus error
is invertible: truncate the geometric series at n.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter BSD.P3.Vol
open scoped ENNReal Topology

namespace BSD.P3.Precision

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
variable {X : ℕ → C} {Y : C}

theorem ocost_pow_le (f : End Y) (t : ℝ) (n : ℕ) :
    ocost (f ^ n) (t*n) ≤ n * ocost f t := by
  induction n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul]
      exact (ocost_id Y le_rfl).le
  | succ n ih =>
      rw [pow_succ', Nat.cast_succ, mul_add, mul_one, Nat.cast_succ, add_mul, one_mul]
      exact (ocost_comp _ _ _ _).trans (add_le_add_left ih _)

theorem ocost_geom_le (f : End Y) (n : ℕ) :
    ocost (∑ i ∈ Finset.range n, f ^ i : End Y) 1 ≤ n * ocost f (-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have he : Real.exp (1 + -1) + Real.exp 0 ≤ Real.exp 1 := by
        simpa using Real.add_one_le_exp 1
      rw [geom_sum_succ, End.mul_def]
      refine (ocost_add _ (𝟙 Y) he).trans ?_
      rw [ocost_id Y le_rfl, add_zero, Nat.cast_succ, add_mul, one_mul]
      exact (ocost_comp _ _ _ _).trans (add_le_add_left ih _)

theorem small_inverse (f : ∀ n : ℕ, End (X n))
    (h : Tendsto (fun n => ocost (f n) (-1)) atTop (𝓝 0)) :
    ∃ g : ∀ n : ℕ, X n ⟶ X n, IsGood g ∧
      IsTiny (fun n => (𝟙 _ - f n) ≫ g n - 𝟙 _) ∧
      IsTiny (fun n => g n ≫ (𝟙 _ - f n) - 𝟙 _) := by
  let g : ∀ n : ℕ, End (X n) := fun n => ∑ i ∈ Finset.range n, f n ^ i
  have hv : Negl (fun n => n * ocost (f n) (-1)) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, ENNReal.mul_div_cancel
      (Nat.cast_pos.mpr hn).ne' (ENNReal.natCast_ne_top n)]
  have hg : IsGood g :=
    HasRate.of_bound 1 (Negl.mono hv (Eventually.of_forall fun n => by
      simpa using ocost_geom_le (f n) n))
  have hp : IsTiny (fun n => f n ^ n) :=
    HasRate.of_bound 0 (Negl.mono hv (Eventually.of_forall fun n => by
      simpa using ocost_pow_le (f n) (-1) n))
  refine ⟨g, hg, hp.neg.congr (Eventually.of_forall fun n => ?_),
    hp.neg.congr (Eventually.of_forall fun n => ?_)⟩
  · change (-_ : End (X n)) = g n * (1 - f n) - 1
    dsimp only [g]
    rw [geom_sum_mul_neg]
    abel
  · change (-_ : End (X n)) = (1 - f n) * g n - 1
    dsimp only [g]
    rw [mul_neg_geom_sum]
    abel

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
