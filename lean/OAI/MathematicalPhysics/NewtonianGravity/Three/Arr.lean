module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Pairs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Change
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.Lift
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lift
open Two Two.Final
variable {d : ℕ} (M : Lift d ℂ) (s : Param → ℝ)

/-- Arr interpretation (gauge of the working section,
i.e., nonsymmetric primitive). -/
def arr : Arr d where
  red _ := (pairsPC d).symm.toEquiv.trans (M.realPart.f.trans (pairsPC d).toEquiv)
  K x := -(s x.1 * M.realPart.cot ((pairsPC d).symm x.2))

/-- Arr interpretation in symmetric primitive. -/
def arrSym : Arr d where
  red := (M.arr s).red
  K x := -(s x.1 * M.realPart.k ((pairsPC d).symm x.2))

theorem arr_f (x : Loc d) :
    (M.arr s).f x = pairsPC d (M.realPart.f ((pairsPC d).symm x.2)) := rfl

theorem arrSym_f (x : Loc d) :
    (M.arrSym s).f x = pairsPC d (M.realPart.f ((pairsPC d).symm x.2)) := rfl

theorem arr_K (x : Loc d) :
    (M.arr s).K x = -(s x.1 * M.realPart.cot ((pairsPC d).symm x.2)) := rfl

theorem arrSym_K (x : Loc d) :
    (M.arrSym s).K x = -(s x.1 * M.realPart.k ((pairsPC d).symm x.2)) := rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three.Lift

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Two Two.Final
variable {d : ℕ} (v w : Pairs d ℝ)

theorem bracket_pairsPC :
    Pairs.bracket v w = std d (pairsPC d v) (pairsPC d w) := by
  rw [Pairs.bracket_apply, std_apply]
  exact congrArg₂ (· - ·) (dotProduct_comm (pairsPC d w).2 (pairsPC d v).1)
    (dotProduct_comm (pairsPC d v).2 (pairsPC d w).1)

theorem bil_zero_pairsPC : Prim.bil 0 (pairsPC d v) (pairsPC d w) = Pairs.pq v w := by
  simp [Prim.bil_apply, Pairs.pq_apply]

theorem bil_half_pairsPC :
    Prim.bil (fun _ => 1 / 2) (pairsPC d v) (pairsPC d w) = Pairs.bracket w v / 2 := by
  rw [Prim.bil_apply, Pairs.bracket_apply, Pairs.pq_apply, Pairs.pq_apply, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [snd_pairsPC, fst_pairsPC]
  ring

end OAI.MathematicalPhysics.NewtonianGravity.Three

end
end

/-!
## Compatibility of lifted maps and arrows
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Lift

open Two Two.Final
variable {d : ℕ} {A B : Lift d ℂ} (s : Param → ℝ)

/-! ### Composition -/

private theorem red_one : ((1 : Lift d ℂ).arr s).red = 1 := by
  funext p
  apply Equiv.ext
  intro z
  change pairsPC d ((realPart 1).f ((pairsPC d).symm z)) = z
  rw [realPart_one]
  exact (pairsPC d).apply_symm_apply _

private theorem red_mul (ha : A.Real) (hb : B.Real) :
    ((A * B).arr s).red = (A.arr s).red * (B.arr s).red := by
  funext p
  apply Equiv.ext
  intro z
  change pairsPC d ((A * B).realPart.f ((pairsPC d).symm z)) =
    pairsPC d (A.realPart.f ((pairsPC d).symm (pairsPC d _)))
  rw [(pairsPC d).symm_apply_apply, realPart_mul ha hb]
  rfl

@[simp] theorem arr_one : (1 : Lift d ℂ).arr s = 1 := by
  refine Arr.ext (red_one s) (funext fun x => ?_)
  rw [arr_K, realPart_one, cot_one, mul_zero, neg_zero, Arr.K_one]

theorem arr_mul (ha : A.Real) (hb : B.Real) :
    (A * B).arr s = A.arr s * B.arr s := by
  refine Arr.ext (red_mul s ha hb) (funext fun x => ?_)
  rw [arr_K, Arr.K_mul, arr_K, arr_K, Arr.fst_eval, Arr.snd_eval, arr_f,
    (pairsPC d).symm_apply_apply, realPart_mul ha hb, cot_mul, mul_add]
  abel

theorem arr_inv (ha : A.Real) :
    (A⁻¹).arr s = (A.arr s)⁻¹ := by
  apply mul_right_cancel (b := A.arr s)
  rw [← arr_mul s ha.inv ha, inv_mul_cancel, arr_one, inv_mul_cancel]

@[simp] theorem arrSym_one : (1 : Lift d ℂ).arrSym s = 1 := by
  refine Arr.ext (red_one s) (funext fun x => ?_)
  rw [arrSym_K, realPart_one, k_one, mul_zero, neg_zero, Arr.K_one]

theorem arrSym_mul (ha : A.Real) (hb : B.Real) :
    (A * B).arrSym s = A.arrSym s * B.arrSym s := by
  refine Arr.ext (red_mul s ha hb) (funext fun x => ?_)
  rw [arrSym_K, Arr.K_mul, arrSym_K, arrSym_K, Arr.fst_eval, Arr.snd_eval, arrSym_f,
    (pairsPC d).symm_apply_apply, realPart_mul ha hb, k_mul, mul_add]
  abel

theorem arrSym_inv (ha : A.Real) :
    (A⁻¹).arrSym s = (A.arrSym s)⁻¹ := by
  apply mul_right_cancel (b := A.arrSym s)
  rw [← arrSym_mul s ha.inv ha, inv_mul_cancel, arrSym_one, inv_mul_cancel]

/-! ### Regularity and yaw

The reduced map is the same in both gauges. For the primitive it is
convenient to work once with an unnamed gauge and the corresponding
contact. -/

open ContinuousLinearMap
variable {s}

private noncomputable def projection (d : ℕ) : Loc d →L[ℝ] Pairs d ℝ :=
  (pairsPC d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (snd ..)

theorem Good.analyticAt_arr_f (ha : A.Good) (s : Param → ℝ) (x : Loc d) :
    AnalyticAt ℝ (A.arr s).f x := by
  let e := (pairsPC d).toContinuousLinearEquiv.toContinuousLinearMap
  exact (e.analyticAt _).comp ((ha.realPart_analyticAt_f _).comp ((projection d).analyticAt x))

theorem Good.fderiv_arr_f (ha : A.Good) (s : Param → ℝ) (x v : Loc d) :
    fderiv ℝ (A.arr s).f x v = pairsPC d
      (fderiv ℝ A.realPart.f ((pairsPC d).symm x.2) ((pairsPC d).symm v.2)) := by
  let e := (pairsPC d).toContinuousLinearEquiv.toContinuousLinearMap
  have h := (ha.realPart_exact.f (projection d x)).hasFDerivAt.comp x
    (projection d).hasFDerivAt
  exact DFunLike.congr_fun (e.hasFDerivAt.comp x h).fderiv v

private structure IsGauge (A : Lift d ℂ) (s : Param → ℝ)
    (a : Arr d) (k : Pairs d ℝ → ℝ) (w : Rn d) : Prop where
  f : a.f = (A.arr s).f
  K : a.K = fun x => -(s x.1 * k ((pairsPC d).symm x.2))
  analytic : ∀ z, AnalyticAt ℝ k z
  dk : ∀ z v, fderiv ℝ k z v = Prim.bil w (pairsPC d z) (pairsPC d v)
    - Prim.bil w (pairsPC d (A.realPart.f z)) (pairsPC d (fderiv ℝ A.realPart.f z v))

private theorem cotGauge (ha : A.Good) (s : Param → ℝ) :
    IsGauge A s (A.arr s) A.realPart.cot 0 := by
  refine ⟨rfl, rfl, ha.realPart_analyticAt_cot, fun z v => ?_⟩
  rw [bil_zero_pairsPC, bil_zero_pairsPC, ha.realPart_exact.dcot]

private theorem symGauge (ha : A.Good) (s : Param → ℝ) :
    IsGauge A s (A.arrSym s) A.realPart.k (fun _ => 1 / 2) := by
  refine ⟨rfl, rfl, ha.realPart_analyticAt_k, fun z v => ?_⟩
  rw [bil_half_pairsPC, bil_half_pairsPC, ha.realPart_exact.dk]

namespace IsGauge

variable {a : Arr d} {k : Pairs d ℝ → ℝ} {w : Rn d} {x : Loc d}

private theorem dK (h : IsGauge A s a k w) (hs : DifferentiableAt ℝ s x.1) (u : Param) (v : PC d) :
    fderiv ℝ a.K x (u, v) =
      -(s x.1 * fderiv ℝ k ((pairsPC d).symm x.2) ((pairsPC d).symm v)
        + k ((pairsPC d).symm x.2) * fderiv ℝ s x.1 u) := by
  rw [h.K]
  have hk := (h.analytic (projection d x)).differentiableAt.hasFDerivAt.comp x
    (projection d).hasFDerivAt
  exact DFunLike.congr_fun ((hs.hasFDerivAt.comp x hasFDerivAt_fst).mul hk).neg.fderiv (u, v)

private theorem yaw (h : IsGauge A s a k w) (ha : A.Good) (hs : DifferentiableAt ℝ s x.1)
    (t : Prim d) :
    a.yaw t x = fderiv ℝ s x.1 ej * k ((pairsPC d).symm x.2) := by
  rw [Arr.yaw, h.dK hs, h.f, ha.fderiv_arr_f]
  simp only [map_zero, mul_zero, zero_add, sub_neg_eq_add]
  exact mul_comm ..

private theorem exactAt (h : IsGauge A s a k w) (ha : A.Good) (hs : DifferentiableAt ℝ s x.1) :
    a.Exact ⟨s, w⟩ ⟨s, w⟩ x := by
  intro v
  rw [h.dK hs, h.dk, map_zero, mul_zero, add_zero, Arr.eval, h.f, ha.fderiv_arr_f, arr_f,
    (pairsPC d).apply_symm_apply, (pairsPC d).apply_symm_apply, mul_sub, neg_sub]
  rfl

private theorem reg (h : IsGauge A s a k w) (ha : A.Good) (hs : (Prim.mk s w).Good x.1) :
    a.Reg ⟨s, w⟩ ⟨s, w⟩ x := by
  have hs' : AnalyticAt ℝ s x.1 := hs.2
  refine ⟨hs, hs, ?_, ?_, ?_⟩
  · rw [h.f]
    exact ha.analyticAt_arr_f s x
  · rw [h.K]
    have hk := (h.analytic _).comp ((projection d).analyticAt x)
    exact ((hs'.comp analyticAt_fst).mul hk).neg
  · exact ((continuous_fst.tendsto x).eventually hs'.eventually_analyticAt).mono
      fun _ hs => h.exactAt ha hs.differentiableAt

end IsGauge

variable {x : Loc d}

theorem Good.reg_arr (ha : A.Good) (hs : (Prim.level (d := d) s).Good x.1) :
    (A.arr s).Reg (Prim.level s) (Prim.level s) x :=
  (cotGauge ha s).reg ha hs

theorem Good.reg_arrSym (ha : A.Good)
    (hs : (Prim.mk (d := d) s (fun _ => 1 / 2)).Good x.1) :
    (A.arrSym s).Reg ⟨s, fun _ => 1 / 2⟩ ⟨s, fun _ => 1 / 2⟩ x :=
  (symGauge ha s).reg ha hs

theorem Good.yaw_arr (ha : A.Good) (hs : DifferentiableAt ℝ s x.1) (t : Prim d) :
    (A.arr s).yaw t x =
      fderiv ℝ s x.1 ej * A.realPart.cot ((pairsPC d).symm x.2) :=
  (cotGauge ha s).yaw ha hs t

theorem Good.yaw_arrSym (ha : A.Good) (hs : DifferentiableAt ℝ s x.1) (t : Prim d) :
    (A.arrSym s).yaw t x =
      fderiv ℝ s x.1 ej * A.realPart.k ((pairsPC d).symm x.2) :=
  (symGauge ha s).yaw ha hs t

end OAI.MathematicalPhysics.NewtonianGravity.Three.Lift
