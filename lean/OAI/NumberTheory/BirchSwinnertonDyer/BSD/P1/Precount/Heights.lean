module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Clear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Heights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Right


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Precount
open MFunc Common ArtinRep

variable (A : ArtinRep ℚ)

private lemma xi_bound : (xi A).BoundRight := by
  obtain ⟨C, hC, h⟩ := xi_ld_bound
  have hc := A.logConductor_nonneg
  refine ⟨C * (2 * A.logConductor + A.dim + 1), by positivity, fun y => ?_⟩
  have hlo := Complex.re_le_norm (rt y)
  have hi := Complex.abs_im_le_norm (rt y)
  have hu := Complex.norm_le_abs_re_add_abs_im (rt y)
  rw [rt_re] at hlo
  rw [rt_im] at hi
  rw [rt_re, rt_im, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hu
  refine (h A _ (rt_re _).ge (2 + |y|) (by simp) (by linarith) (by linarith)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  change A.logConductor + _ * lcost y ≤ _
  linarith [mul_le_mul_of_nonneg_left (lcost_lb y) hc, lcost_pos y]

private lemma pole_bound (n : ℕ) : (poleFactor n).BoundRight := by
  refine ⟨4*(n:ℝ)+1, by positivity, fun y => (poleFactor_bound n (rt_re y).ge).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left (lcost_lb y) (Nat.cast_nonneg (α := ℝ) n), lcost_pos y]

theorem bound : (xi A / poleFactor A.invDim).BoundRight := by
  obtain ⟨C, hC, hc⟩ := xi_bound A
  obtain ⟨D, hD, hd⟩ := pole_bound A.invDim
  refine ⟨C+D, by positivity, fun y => ?_⟩
  rw [← add_sub_cancel_left (logDeriv (poleFactor _) (rt y)) (logDeriv _ _),
    ← xi_ld_split A (by norm_num), add_mul]
  exact (norm_sub_le ..).trans (add_le_add (hc y) (hd y))

/-- A fixed Brauer expression. -/
structure Expression where
  n : ℕ
  B : Fin n → ArtinTerm
  c : Fin n → ℤ
  line (i) : (B i).A.dim = 1
  eqn : Combo A (fun i => (B i).A.coind ℚ) c

theorem exists_expression : Nonempty (Expression A) := by
  obtain ⟨n,B,c,hd,h⟩ := brauer A
  exact ⟨n,B,c,hd,h⟩

variable {A}

/-- Zeros of cleared Hecke factors (with their orders), weighted by absolute
Brauer coefficients plus one, and a separate charge to undo the clearing
factor on the Artin side. This both dominates the absolute completed orders
and pays for all Hecke zeros even if some coefficient should be zero. -/
def budget (e : Expression A) : ℂ → ℕ :=
  (∑ i, ((e.c i).natAbs + 1) • (xi ((e.B i).A.coind ℚ)).mass) + (poleFactor A.invDim).mass

theorem mass_le (e : Expression A) : (xi A / poleFactor A.invDim).mass ≤ budget e := by
  intro z
  rw [mass, ord_div, ord_combo e.eqn, budget, Pi.add_apply, Finset.sum_apply]
  refine (Int.natAbs_sub_le ..).trans (add_le_add ((Int.natAbs_sum_le ..).trans ?_) le_rfl)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Int.natAbs_mul, Pi.smul_apply, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem light (e : Expression A) : Light (budget e) := by
  apply Light.add
  · exact Light.sum _ fun i =>
      ((xi_had _).light (xi_fe _) (xi_line_nonneg _ (e.line i)) (xi_bound _)).nsmul _
  · refine (poleFactor_had _).light (poleFactor_fe _) (fun z => ?_) (pole_bound _)
    rw [poleFactor_ord]
    split_ifs <;> positivity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Precount
