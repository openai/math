module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Close
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorStack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.GradeFlagSum

/-!
# Sector-compatible grids

View a stack of sectors also as a direct sum over rows, each row
itself sector-stacked. Compatibility means the row inclusions
intertwine the sector projectors.

On flags split across rows, width is sum of widths, and grading sectors
is grading on each row. We use both properties against a small
distance moved in grading rows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace MRP
open Arr
variable {R Λ : Type} [Fintype R] [Fintype Λ]

structure Grid (X : C.Stack Λ) (Y : R → C.Stack Λ) where
  base : C.Stack R
  part : base.part = fun r => (Y r).total
  total : base.total = X.total
  square (r s) :
    (X.inc s ⊚ X.pr s) ⊚ base.inc r =
      base.inc r ⊚ ((Y r).inc s ⊚ (Y r).pr s)

namespace Grid
variable {X : C.Stack Λ} {Y : R → C.Stack Λ} (g : Grid X Y)

/-- Base stack with parts and total set definitionally. -/
abbrev rows : C.Stack R where
  part r := (Y r).total
  total := X.total
  inc := g.base.inc
  pr := g.base.pr
  inc_on r := by simpa only [g.total, g.part] using g.base.inc_on r
  pr_on r := by simpa only [g.total, g.part] using g.base.pr_on r
  pr_inc r := by simpa only [g.part] using g.base.pr_inc r
  pr_inc_ne h := by simpa only [g.part] using g.base.pr_inc_ne h
  sum_inc_pr := by simpa only [g.total] using g.base.sum_inc_pr

theorem rows_part (r) : g.rows.part r = (Y r).total := rfl
theorem rows_total : g.rows.total = X.total := rfl

theorem proj (s) :
    X.inc s ⊚ X.pr s = g.rows.diag g.rows fun r => (Y r).inc s ⊚ (Y r).pr s := by
  apply g.rows.inc_ext (X := X.total)
  · rw [g.rows_total]; wt
  · exact g.rows.diag_on ..
  intro r
  rw [Stack.diag_inc _ _ (by intro; rw [g.rows_part]; wt)]
  exact g.square ..

theorem sector (s) : (X.inc s).im = g.rows.box fun r => ((Y r).inc s).im := by
  have h (Z : C.Stack Λ) : (Z.inc s ⊚ Z.pr s).im = (Z.inc s).im :=
    (Z.epi_pr s).im_comp (by wt)
  simp_rw [← h, g.proj]
  exact g.rows.im_diag _ (by intro; rw [g.rows_part]; wt)

theorem mask (A : Set Λ) :
    X.mask A = g.rows.box fun r => (Y r).mask A := by
  simp_rw [Stack.mask_eq_sup, g.sector]
  exact (g.rows.box_finset_sup _ (fun s r => ((Y r).inc s).im)).symm

theorem gradedCut [LinearOrder Λ] (U : R → C.Cut) :
    X.gradedCut (g.rows.box U) = g.rows.box fun r => (Y r).gradedCut (U r) := by
  simp_rw [Stack.gradedCut, X.box_eq, fun r => (Y r).box_eq, Stack.map_inc_gradeCut,
    g.mask, g.sector, ← Stack.box_sup, ← Stack.box_inf]
  exact (g.rows.box_finset_sup _ (fun s r =>
    ((Y r).inc s).im ⊓ ((Y r).mask (Set.Iio s) ⊔ U r))).symm

variable [C.Length] [C.Complete]

theorem gradedFlag [LinearOrder Λ] (F : ∀ r, (Y r).total.Flag) :
    X.gradedFlag (g.rows.boxFlag F) = g.rows.boxFlag fun r => (Y r).gradedFlag (F r) :=
  atCut_ext fun t => by
    simp_rw [Stack.atCut_gradedFlag, Stack.atCut_boxFlag, Stack.atCut_gradedFlag, g.gradedCut]

theorem chargeFlag (c : Λ → ℝ) :
    X.chargeFlag c = g.rows.boxFlag fun r => (Y r).chargeFlag c :=
  atCut_ext fun t => by
    simp_rw [Stack.atCut_boxFlag, Stack.atCut_chargeFlag, g.mask]

theorem width (F : ∀ r, (Y r).total.Flag) (c : Λ → ℝ) :
    X.width (g.rows.boxFlag F) c = ∑ r, (Y r).width (F r) c := by
  simp_rw [Stack.width, g.chargeFlag, Stack.pair_boxFlag, sum_sub_distrib, sum_neg_distrib]

variable [LinearOrder R]

theorem regrade [LinearOrder Λ] (F : X.total.Flag) :
    ∑ r, dist ((Y r).gradedFlag (g.rows.gradeFlag F r))
      (g.rows.gradeFlag (X.gradedFlag F) r)^2 ≤ dist (g.rows.gradedFlag F) F ^ 2 := by
  have h : g.rows.gradeFlag (X.gradedFlag (g.rows.gradedFlag F)) =
      fun r => (Y r).gradedFlag (g.rows.gradeFlag F r) := by
    rw [show g.rows.gradedFlag F = g.rows.boxFlag (g.rows.gradeFlag F) from rfl, g.gradedFlag, Stack.gradeFlag_boxFlag]
  have le := g.rows.sum_dist_gradeFlag (X.gradedFlag (g.rows.gradedFlag F)) (X.gradedFlag F)
  rw [h] at le
  exact le.trans
    ((X.via_gradedFlag.dist_map_sq_le ..).trans (one_mul _).le)

end Grid

variable [C.Tensor] [C.Rectangle] [C.Length] [C.Complete] [C.ProductLength]

theorem width_rFlag (X : C.Stack Λ) (Z : C.Ob) (F : X.total.Flag) (c : Λ → ℝ) :
    (X.tensorLeft Z).width (Z.rFlag X.total F) c = Z.rk * X.width F c := by
  rw [Stack.width, Stack.tensorLeft_chargeFlag, Stack.tensorLeft_chargeFlag, Stack.width,
    mul_sub, mul_neg]
  exact congrArg₂ (fun x y => -x - y) ((Z.via_rFlag X.total).pair_map ..)
    ((Z.via_rFlag X.total).pair_map ..)

private theorem width_scale (X : C.Stack Λ) (Z : C.Ob) (c : Λ → ℝ) (δ : ℝ) :
    2 * (δ * Real.sqrt (Z.rk * X.total.rk)) * size ((X.tensorLeft Z).chargeFlag c) =
    2 * δ * Z.rk * Real.sqrt X.total.rk * Real.sqrt (∑ s, (X.part s).rk * (c s)^2) := by
  rw [Stack.size_chargeFlag]
  simp only [Stack.tensorLeft_part, Ob.rk_mul, mul_assoc, ← mul_sum,
    Real.sqrt_mul Z.rk_nonneg]
  conv_rhs => rw [← Real.mul_self_sqrt Z.rk_nonneg]
  ring

variable [Fintype J] {X : C.Stack Λ} {t : Test C J}
  {π : Λ → Equiv.Perm J} {d : Display t X π}

/-- Width and regrading estimates, assuming the grading is realized on
a sector-compatible grid and moves this flag little. -/
theorem Grid.close (g : Grid (X.tensorLeft t.Z) d.Y)
    (hg : ∀ (F : X.total.Flag) r, d.grade r F = g.rows.gradeFlag (t.Z.rFlag X.total F) r)
    {F : X.total.Flag} {δ : ℝ}
    (herr : dist (g.rows.gradedFlag (t.Z.rFlag X.total F)) (t.Z.rFlag X.total F) ≤
      δ * Real.sqrt (t.Z.rk * X.total.rk)) :
    d.Close F δ where
  width c := by
    simp_rw [hg]
    rw [← width_scale, ← width_rFlag, ← g.width]
    exact ((X.tensorLeft t.Z).width_dist ..).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr zero_le_two) (size_nonneg _))
  regrade := by
    simp_rw [hg, ← X.tensorLeft_graded_rFlag]
    rw [← Real.sq_sqrt (mul_nonneg t.Z.rk_nonneg X.total.rk_nonneg), ← mul_pow]
    exact (g.regrade _).trans (pow_le_pow_left₀ dist_nonneg herr _)

end MRP
end OAI.NumberTheory.BSD.RADCOM
