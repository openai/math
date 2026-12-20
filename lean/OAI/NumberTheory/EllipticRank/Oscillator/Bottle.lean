module
public import OAI.NumberTheory.RankCircuits.Glaze.Walk

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square Real
set_option synthInstance.maxSize 4096

namespace Glaze

section
variable {I : Type} [Fintype I]

private def Budget (A : Matrix I I ℝ) (u : ℝ) :=
  ∀ i, ∑ j, ‖A i j‖ ≤ exp u

private theorem Budget.mul {A B : Matrix I I ℝ} {u v}
    (a : Budget A u) (b : Budget B v) :
    Budget (A*B) (u+v) := by
  intro i
  simp only [Matrix.mul_apply, exp_add]
  apply (Finset.sum_le_sum fun j _ => norm_sum_le ..).trans
  rw [Finset.sum_comm]
  simp only [norm_mul, ← Finset.mul_sum]
  apply (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (b j) (norm_nonneg _)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (a i) (exp_pos _).le

private theorem Guard.budget {A : Matrix I I ℝ} {u} (a : Guard u A) :
    Budget A u :=
  fun i => (Finset.sum_le_sum fun _ _ => norm_weight _).trans (Guard.iff.mp a i)

private theorem guard_int {M : Matrix I I ℤ} {u} (b : Budget (pushZ M) u) :
    Guard u (pushZ M) := by
  refine Guard.iff.mpr fun i => le_trans (Finset.sum_le_sum fun j _ => ?_) (b i)
  change weight (M i j : ℝ) ≤ _
  unfold weight
  split
  · exact norm_nonneg _
  · rename_i h
    have a : M i j ≠ 0 := by exact_mod_cast h
    refine max_le ?_ le_rfl
    rw [Real.norm_eq_abs]
    change 1 ≤ |(M i j : ℝ)|
    exact_mod_cast (Int.one_le_abs a)

end

variable {K L : Type} [Field K] [NumberField K] [Fintype L]

private theorem budget_render (A : Matrix L L K) : Budget (render A) (1 + rowHt A) := by
  classical
  intro i
  simp only [Fintype.sum_prod_type, render, Matrix.of_apply]
  calc _ ≤ ∑ j, 2 * ‖i.2 (A i.1 j)‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply le_trans (Finset.sum_le_sum fun k _ => norm_add_le ..)
          rw [Finset.sum_add_distrib]
          simpa [apply_ite (‖·‖),two_mul] using
            add_le_add (Complex.abs_re_le_norm (i.2 (A i.1 j))) (Complex.abs_im_le_norm _)
       _ ≤ _ := by
          rw [← Finset.mul_sum,exp_add]
          exact mul_le_mul (by linarith [Real.add_one_le_exp (1:ℝ)]) (le_rowHt ..)
            (by positivity) (by positivity)

open Module

theorem guard_bottle (k : Kit K) {A : Matrix L L K} (h : Integral A) :
    Guard (k.cost + log (finrank ℚ K) + (1 + rowHt A) +
      (k.cost + log (finrank ℚ K))) (back k * render A * forth k) := by
  have b := ((guard_back k).budget.mul (budget_render A)).mul (guard_forth k).budget
  obtain ⟨m,e,-⟩ := ruler_back k A h
  rw [← e] at b ⊢
  exact guard_int b

theorem bottle_off (k : Kit K) (A : Matrix L L K) (i j : L × Arch K)
    (h : A i.1 j.1 = 0) :
    (back (L:=L) k * render A * forth (L:=L) k) i j = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases a : y.1 = j.1
  · apply mul_eq_zero_of_left
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases b : i.1 = x.1
    · simp [render,← b,a,h]
    · simp [back,tile,b]
  · rw [forth_off _ _ _ a,mul_zero]

end Glaze

namespace Square.Station
open NSA Growth HX

variable (z : Station)

theorem bottled_off (A : z.mat) (i j)
    (h : A (ifst i) (ifst j) = 0) :
    z.bottled A i j = 0 := by
  zstd z with h
  exact Glaze.bottle_off _ _ _ _ h

theorem scoped_bottled {A} (a : z.OK A) :
    z.Scoped (z.k.kitCost z.kit + hlog z.k.dg + (1 + NF.ht A) +
      (z.k.kitCost z.kit + hlog z.k.dg)) (z.bottled A) := by
  zstd z with a
  exact Glaze.guard_bottle _ a

variable {z} (p : z.Scope) {o : Obs z.G}

theorem Scope.tender_ok {A} (a : z.OK A) (h : z.ht A ≺ₐ[o.q.v] p.w) :
    p.Tender o (z.bottled A) := by
  have d : 0 ≤ hlog z.k.dg := by
    have g := z.k.dg_ge
    standardize with g
    exact Real.log_nonneg g
  have : 0 ≤ NF.ht A := by standardize; exact rowHt_nonneg _
  unfold Params.ht at h
  refine ⟨_,?_,?_,z.scoped_bottled a⟩
  all_goals trop [z.fits.kit,z.fits.log_dg]

end Square.Station

end OAI.NumberTheory.RankCircuits
