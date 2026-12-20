module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Statement
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Laws
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeFlag

/-!
# Covariance reduction

Covariance vanishes exactly on grading sectors before records. So
it is bounded via regrading and Cauchy-Schwarz.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace MRP.Display
open Arr
variable [C.Tensor] [C.Rectangle] [Fintype J] {Λ : Type} [Fintype Λ]
variable {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {d : Display t X π}
variable [C.Length] [C.Complete]

/-- Accuracy without covariance. -/
structure Close (d : Display t X π) (F : X.total.Flag) (δ : ℝ) : Prop where
  width (c : Λ → ℝ) :
    |(∑ r, (d.Y r).width (d.grade r F) c) - t.Z.rk * X.width F c| ≤
      2 * δ * t.Z.rk * Real.sqrt X.total.rk * Real.sqrt (∑ s, (X.part s).rk * (c s)^2)
  regrade [LinearOrder Λ] :
    ∑ r, (dist ((d.Y r).gradedFlag (d.grade r F)) (d.grade r (X.gradedFlag F)))^2 ≤
      δ^2 * (t.Z.rk * X.total.rk)

namespace Valid
open MeasureTheory
variable [C.ProductLength] [C.PureRects] (hd : d.Valid)
include hd

/-- Score length in a record of a split flag. -/
theorem len_grade_boxFlag (r) (F : ∀ s, (X.part s).Flag) :
    len (d.grade r (X.boxFlag F)) = ∑ s, t.mass (π s) r * len (F s) := by
  rw [len_eq_cut]
  simp_rw [fun s => len_eq_cut (F s), ← integral_const_mul]
  rw [← integral_finsetSum _ fun s _ => (integrable_tail (F s)).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  change len ((d.grade r (X.boxFlag F)).atCut a) - (if a ≤ 0 then (d.Y r).total.rk else 0) =
    ∑ s, t.mass (π s) r * (len ((F s).atCut a) - (if a ≤ 0 then (X.part s).rk else 0))
  simp_rw [hd.atCut_grade, X.atCut_boxFlag, hd.len_gradeCut_box r (fun s => (F s).atCut_le _),
    mul_sub, sum_sub_distrib]
  split
  · simp_rw [(d.Y r).rk_total, hd.rank_part]
  · simp

variable {F : X.total.Flag} {δ : ℝ}

theorem decorrelate [LinearOrder Λ] (F : X.total.Flag) (z : Record J → ℝ)
    (h0 : ∀ s, ∑ r, t.mass (π s) r * z r = 0) :
    ∑ r, z r * len (d.grade r (X.gradedFlag F)) = 0 := by
  simp_rw [Stack.gradedFlag, hd.len_grade_boxFlag, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s _ => ?_
  simp_rw [← mul_assoc, mul_comm (z _) (t.mass ..)]
  rw [← sum_mul, h0, zero_mul]

omit [C.Complete] in
private theorem second (z : Record J → ℝ) {K : ℝ}
    (h2 : ∀ s, ∑ r, t.mass (π s) r * (z r)^2 ≤ K^2 * t.Z.rk) :
    ∑ r, (|z r| * Real.sqrt (d.Y r).total.rk)^2 ≤ K^2 * (t.Z.rk * X.total.rk) := by
  simp_rw [mul_pow, sq_abs, Real.sq_sqrt (Ob.rk_nonneg _), Stack.rk_total,
    hd.rank_part, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  simp_rw [← mul_assoc, mul_comm ((z _)^2) (t.mass ..)]
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h2 _) (Ob.rk_nonneg _)

theorem accurate (hc : d.Close F δ) (hδ : 0 ≤ δ) : d.Accurate F δ where
  width := hc.width
  regrade := hc.regrade
  covariance z K hK h0 h2 := by
    let : LinearOrder Λ := LinearOrder.lift' _ (Fintype.equivFin Λ).injective
    let A r := (d.Y r).gradedFlag (d.grade r F)
    let B r := d.grade r (X.gradedFlag F)
    let M := t.Z.rk * X.total.rk
    rw [← sub_zero (∑ r, _), ← hd.decorrelate F z h0, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ r, |z r| * Real.sqrt (d.Y r).total.rk * dist (A r) (B r) := by
        refine sum_le_sum fun r _ => ?_
        have e : len (A r) = len (d.grade r F) :=
          ((d.Y r).via_gradedFlag.len_map _).trans (one_mul _)
        rw [← e, ← mul_sub, abs_mul, mul_assoc, ← Ob.rate_flag (d.Y r).total]
        exact mul_le_mul_of_nonneg_left (abs_len_sub (A r) (B r)) (abs_nonneg _)
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt ..
      _ ≤ Real.sqrt (K^2 * M) * Real.sqrt (δ^2 * M) := mul_le_mul
        (Real.sqrt_le_sqrt (hd.second z h2)) (Real.sqrt_le_sqrt hc.regrade)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = δ * K * M := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hK, Real.sqrt_sq hδ, mul_mul_mul_comm,
          Real.mul_self_sqrt (mul_nonneg (Ob.rk_nonneg _) (Ob.rk_nonneg _)), mul_comm K]

end Valid
end MRP.Display
end OAI.NumberTheory.BSD.RADCOM
