module

public import OAI.NumberTheory.Langlands.Operate

/-!
# The integral basis choice for reading

One can just use a fixed choice, but the ambiguity has no effect
even for the digit **map**: the discrepancy has range of rate zero.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame NumberField Module Filter

variable {o : OrdFrame} {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J]

theorem small_of_centered (b : Basis J ℤ (𝓞 F)) (m : Axes o) (W U : Width o)
    {K : Type} [Field K] {l : Axes o} (f : Op F m K l)
    (r : ∀ n, vec F m W n → sheet F m n) (hlift : ∀ n x, printSheet W n (r n x) = x)
    (h : ∀ n x i j, b.repr (r n x i) j * 2 ∈ Set.Ioc (-((W.L n : ℕ) : ℤ)) (W.L n : ℕ)) :
    o.labScale.Small (fun n x => operate W U f n x - printSheet U n (f n (r n x))) := by
  suffices hc : Controlled W.w r by
    have hm := realize_lift W U f r hc
    simp only [hlift] at hm
    exact hm
  let C := ∑ j, house (b j : F)
  have c0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => house_nonneg _
  refine ⟨(Gauge.ofWidth W).cMul (C+1) (by linarith),
    Eventually.of_forall fun n x i => ?_⟩
  change _ ≤ (C+1) * (W.L n : ℝ)
  rw [mul_comm]
  refine le_trans (b := (W.L n : ℝ) * C) ?_ (by gcongr; simp)

  have hx : ∑ j, ((b.repr (r n x i) j : ℤ) : F) * b j = (r n x i : F) := by
    have ha := congrArg (algebraMap (𝓞 F) F) (b.sum_repr (r n x i))
    simp only [map_sum, map_zsmul] at ha
    simp only [zsmul_eq_mul] at ha
    exact ha
  dsimp only [C]
  rw [← hx, Finset.mul_sum]
  refine le_trans (house_sum_le_sum_house _ _) ?_
  refine Finset.sum_le_sum fun j _ => le_trans (house_mul_le _ _) ?_
  rw [house_intCast, Int.cast_abs]
  apply mul_le_mul_of_nonneg_right _ (house_nonneg _)
  obtain ⟨hj,hj'⟩ := h n x i j
  have hj : |b.repr (r n x i) j| ≤ (W.L n : ℕ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  exact_mod_cast hj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
