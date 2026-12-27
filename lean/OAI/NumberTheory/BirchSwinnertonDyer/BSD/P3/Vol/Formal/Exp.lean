module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentDefs
import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial

namespace BSD.P3.Vol.Formal

variable {C D : Type*} [Category C] [Preadditive C] [Linear ℝ C]
    [Category D] [Preadditive D] [Linear ℝ D] {A B : C}

/-- Operator-valued exponential, negative sign (Laplace transform convention). -/
def Exp (s : End A) : End (of A) :=
  fun n => ((-1 : ℝ) ^ n / n.factorial) • s ^ n

theorem Exp_apply (s : End A) (n : ℕ) :
    Exp s n = ((-1 : ℝ) ^ n / n.factorial) • s ^ n :=
  rfl

@[simp]
theorem Exp_apply_zero (s : End A) :
    Exp s 0 = (1 : End A) := by
  simp [Exp_apply]

@[simp]
theorem moment_Exp (s : End A) (p : ℝ[X]) :
    moment (Exp s) p = aeval s p := by
  suffices moment (Exp s) = (aeval s).toLinearMap by exact DFunLike.congr_fun this p
  refine (basisMonomials ℝ).ext ?_
  intro n
  simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, moment_X_pow, Exp_apply]
  have h : ((-1 : ℝ) ^ n * n.factorial) * ((-1) ^ n / n.factorial) = 1 := by
    rw [mul_assoc, mul_div_assoc', mul_comm (n.factorial : ℝ),
      mul_div_cancel_right₀ _ (by simp [Nat.factorial_ne_zero]), ← mul_pow]
    simp
  erw [smul_smul, h, one_smul]
  change s ^ n = aeval s (X ^ n)
  rw [map_pow, aeval_X]

theorem Exp_smul_one (c : ℝ) :
    Exp (c • (1 : End A)) = time A c := by
  apply Formal.ext
  intro n
  rw [time_apply, Exp_apply, smul_pow, one_pow, smul_smul, div_mul_eq_mul_div,
    ← mul_pow, neg_one_mul]
  rfl

@[simp]
theorem Exp_zero : Exp (0 : End A) = 1 := by
  simpa using (Exp_smul_one (A := A) 0)

theorem Exp_square {s : End A} {t : End B} {f : A ⟶ B} (h : s ≫ f = f ≫ t) :
    Exp s ≫ const f = const f ≫ Exp t := by
  apply Formal.ext; intro n
  have q (k : ℕ) : (s ^ k) ≫ f = f ≫ (t ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih,
         ← Category.assoc, h, Category.assoc]
  rw [comp_const_apply, const_comp_apply, Exp_apply, Exp_apply]
  erw [Linear.smul_comp, Linear.comp_smul, q]

private theorem scalar (i j : ℕ) :
    ((-1 : ℝ) ^ (i + j) / (i + j).factorial) * ((i + j).choose i) =
      ((-1 : ℝ) ^ i / i.factorial) * ((-1) ^ j / j.factorial) := by
  have h : ((i + j).choose i : ℝ) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j))
  rw [pow_add, div_mul_div_comm, div_mul_eq_mul_div]
  rw [div_eq_div_iff (by simp [Nat.factorial_ne_zero]) (by simp [Nat.factorial_ne_zero])]
  rw [mul_assoc (_ * _) _ (_ * _), ← mul_assoc _ _ (j.factorial : ℝ), h]

theorem Exp_add {s t : End A} (h : Commute s t) :
    Exp (s + t) = Exp s * Exp t := by
  rw [add_comm s t]
  apply Formal.ext; intro n
  rw [End.mul_def, comp_apply, Exp_apply, h.symm.add_pow', Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  change (_ : ℝ) • (n.choose i • (t ^ i * s ^ j)) = _
  obtain rfl : i + j = n := Finset.mem_antidiagonal.mp hij
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, scalar, (h.symm.pow_left i).pow_right j,
    End.mul_def, Exp_apply, Exp_apply]
  erw [Linear.smul_comp, Linear.comp_smul, smul_smul]

@[simp] theorem Exp_mul_Exp_neg (s : End A) :
    Exp s * Exp (-s) = 1 := by
  rw [← Exp_add ((Commute.refl s).neg_right), add_neg_cancel, Exp_zero]

@[simp] theorem Exp_neg_mul_Exp (s : End A) :
    Exp (-s) * Exp s = 1 := by
  rw [← Exp_add ((Commute.refl s).neg_left), neg_add_cancel, Exp_zero]

instance (s : End A) : IsIso (Exp s) :=
  ⟨⟨Exp (-s), Exp_neg_mul_Exp s, Exp_mul_Exp_neg s⟩⟩

theorem map_Exp (F : C ⥤ D) [F.Additive] [F.Linear ℝ] (s : End A) :
    (map F).map (Exp s) = Exp (F.map s) := by
  apply Formal.ext; intro n
  have h (k : ℕ) : F.map (s ^ k) = (show End (F.obj A) from F.map s) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Functor.map_comp, ih]
  rw [map_map_apply, Exp_apply, Exp_apply]
  erw [Functor.map_smul, h]

end BSD.P3.Vol.Formal

end OAI.NumberTheory.BirchSwinnertonDyer
