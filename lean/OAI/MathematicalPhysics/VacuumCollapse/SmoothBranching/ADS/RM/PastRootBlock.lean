module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight

/-!
# Direct sums of fields

Elementary algebra of direct sums, used in lifting the field
equation to a pair of fields (wave and elliptic).

The inclusions and projections have finite rows and columns.
Still, with totalized infinite summation, be careful about identities
valid on *all* sequences. For example,

* `sumCol A B x` works as expected, unconditionally.
* `sumRow A B x` works as expected e.g. when A and B are row-finite;
  otherwise, one should restrict the input.

This file deals mostly with identities that don't need input restrictions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro

variable {I J K L : Type}

/-! ### Projections and inclusions -/

theorem sumLeft_ap (x : CField (I ⊕ J)) (p) :
    sumLeft x p = x (p.1, .inl p.2) :=
  MatOp.reindex_ap ..

theorem sumRight_ap (x : CField (I ⊕ J)) (p) :
    sumRight x p = x (p.1, .inr p.2) :=
  MatOp.reindex_ap ..

private theorem inl_inj : Function.Injective fun p : CIdx × I =>
    ((p.1, .inl p.2) : CIdx × (I ⊕ J)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

private theorem inr_inj : Function.Injective fun p : CIdx × J =>
    ((p.1, .inr p.2) : CIdx × (I ⊕ J)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

theorem rowFin_sumLeft : (@sumLeft I J).RowFin := .reindex _
theorem rowFin_sumRight : (@sumRight I J).RowFin := .reindex _
theorem colFin_sumLeft : (@sumLeft I J).ColFin := .reindex inl_inj
theorem colFin_sumRight : (@sumRight I J).ColFin := .reindex inr_inj

theorem sumLeft_dag_inl (x : CField I) (k i) :
    (@sumLeft I J)† x (k, .inl i) = x (k, i) :=
  MatOp.dag_reindex_ap_mem inl_inj x (k, i)

theorem sumRight_dag_inr (y : CField J) (k j) :
    (@sumRight I J)† y (k, .inr j) = y (k, j) :=
  MatOp.dag_reindex_ap_mem inr_inj y (k, j)

theorem sumLeft_dag_inr (x : CField I) (k j) :
    (@sumLeft I J)† x (k, .inr j) = 0 := by
  apply MatOp.dag_reindex_ap_notMem
  rintro ⟨p, h⟩
  cases h

theorem sumRight_dag_inl (y : CField J) (k i) :
    (@sumRight I J)† y (k, .inl i) = 0 := by
  apply MatOp.dag_reindex_ap_notMem
  rintro ⟨p, h⟩
  cases h

theorem sumLeft_sumLeft (x : CField I) :
    (@sumLeft I J) (sumLeft† x) = x := by
  funext p; rw [sumLeft_ap, sumLeft_dag_inl]

theorem sumRight_sumRight (y : CField J) :
    (@sumRight I J) (sumRight† y) = y := by
  funext p; rw [sumRight_ap, sumRight_dag_inr]

theorem sumLeft_sumRight (y : CField J) :
    (@sumLeft I J) (sumRight† y) = 0 := by
  funext p; rw [sumLeft_ap, sumRight_dag_inl]; rfl

theorem sumRight_sumLeft (x : CField I) :
    (@sumRight I J) (sumLeft† x) = 0 := by
  funext p; rw [sumRight_ap, sumLeft_dag_inr]; rfl

theorem sum_ext {x y : CField (I ⊕ J)} (hl : sumLeft x = sumLeft y)
    (hr : sumRight x = sumRight y) : x = y := by
  funext p
  obtain ⟨k, i|j⟩ := p
  · simpa only [sumLeft_ap] using congrFun hl (k, i)
  · simpa only [sumRight_ap] using congrFun hr (k, j)

theorem sumLeft_sumPair (x : CField I) (y : CField J) :
    sumLeft (sumPair x y) = x := by
  rw [sumPair, MatOp.ap_add, sumLeft_sumLeft, sumLeft_sumRight, add_zero]

theorem sumRight_sumPair (x : CField I) (y : CField J) :
    sumRight (sumPair x y) = y := by
  rw [sumPair, MatOp.ap_add, sumRight_sumLeft, sumRight_sumRight, zero_add]

theorem sumPair_parts (x : CField (I ⊕ J)) :
    sumPair (sumLeft x) (sumRight x) = x :=
  sum_ext (sumLeft_sumPair ..) (sumRight_sumPair ..)

theorem sumLeft_mul_sumLeft : @sumLeft I J ⊚ sumLeft† = 1 :=
  MatOp.reindex_mul_dag inl_inj

theorem sumRight_mul_sumRight : @sumRight I J ⊚ sumRight† = 1 :=
  MatOp.reindex_mul_dag inr_inj

theorem sumLeft_mul_sumRight : @sumLeft I J ⊚ sumRight† = 0 :=
  MatOp.run_inj <| LinearMap.ext fun _ => by
    rw [rowFin_sumLeft.mul_ap, sumLeft_sumRight, MatOp.zero_ap]

theorem sumRight_mul_sumLeft : @sumRight I J ⊚ sumLeft† = 0 :=
  MatOp.run_inj <| LinearMap.ext fun _ => by
    rw [rowFin_sumRight.mul_ap, sumRight_sumLeft, MatOp.zero_ap]

theorem sumLeft_add_sumRight :
    sumLeft† ⊚ @sumLeft I J + sumRight† ⊚ sumRight = 1 :=
  MatOp.run_inj <| LinearMap.ext fun x => by
    rw [MatOp.add_ap, colFin_sumLeft.dag.mul_ap, colFin_sumRight.dag.mul_ap, MatOp.one_ap]
    exact sumPair_parts x

theorem sumCol_ext {A B : COp K (I ⊕ J)}
    (hl : sumLeft ⊚ A = sumLeft ⊚ B) (hr : sumRight ⊚ A = sumRight ⊚ B) : A = B :=
  MatOp.run_inj <| LinearMap.ext fun x => by
    apply sum_ext
    · rw [← rowFin_sumLeft.mul_ap, ← rowFin_sumLeft.mul_ap, hl]
    · rw [← rowFin_sumRight.mul_ap, ← rowFin_sumRight.mul_ap, hr]

theorem sumRow_ext {A B : COp (I ⊕ J) K}
    (hl : A ⊚ sumLeft† = B ⊚ sumLeft†) (hr : A ⊚ sumRight† = B ⊚ sumRight†) : A = B :=
  MatOp.dag_injective <| sumCol_ext
    (by simpa only [MatOp.dag_mul, MatOp.dag_dag] using congrArg MatOp.dag hl)
    (by simpa only [MatOp.dag_mul, MatOp.dag_dag] using congrArg MatOp.dag hr)

/-! ### Columns, rows and diagonal -/

theorem sumCol_ap (A : COp K I) (B : COp K J) (x) :
    sumCol A B x = sumPair (A x) (B x) := by
  rw [sumCol, sumPair, MatOp.add_ap, colFin_sumLeft.dag.mul_ap, colFin_sumRight.dag.mul_ap]

theorem sumLeft_mul_sumCol (A : COp K I) (B : COp K J) :
    sumLeft ⊚ sumCol A B = A :=
  MatOp.run_inj <| LinearMap.ext fun x => by
    rw [rowFin_sumLeft.mul_ap, sumCol_ap, sumLeft_sumPair]

theorem sumRight_mul_sumCol (A : COp K I) (B : COp K J) :
    sumRight ⊚ sumCol A B = B :=
  MatOp.run_inj <| LinearMap.ext fun x => by
    rw [rowFin_sumRight.mul_ap, sumCol_ap, sumRight_sumPair]

theorem dag_sumCol (A : COp K I) (B : COp K J) :
    (sumCol A B)† = sumRow A† B† := by
  rw [sumCol, sumRow, MatOp.dag_add, MatOp.dag_mul, MatOp.dag_mul,
    MatOp.dag_dag, MatOp.dag_dag]

theorem dag_sumRow (A : COp I K) (B : COp J K) :
    (sumRow A B)† = sumCol A† B† := by
  rw [sumCol, sumRow, MatOp.dag_add, MatOp.dag_mul, MatOp.dag_mul]

theorem sumRow_mul_left (A : COp I K) (B : COp J K) :
    sumRow A B ⊚ sumLeft† = A :=
  MatOp.dag_injective <| by rw [MatOp.dag_mul, MatOp.dag_dag, dag_sumRow, sumLeft_mul_sumCol]

theorem sumRow_mul_right (A : COp I K) (B : COp J K) :
    sumRow A B ⊚ sumRight† = B :=
  MatOp.dag_injective <| by rw [MatOp.dag_mul, MatOp.dag_dag, dag_sumRow, sumRight_mul_sumCol]

theorem sumRow_ap {A : COp I K} {B : COp J K} (ha : A.RowFin) (hb : B.RowFin) (x) :
    sumRow A B x = A (sumLeft x) + B (sumRight x) := by
  rw [sumRow, MatOp.add_ap, ha.mul_ap, hb.mul_ap]

theorem sumDiag_ap {A : COp I K} {B : COp J L} (ha : A.RowFin) (hb : B.RowFin) (x) :
    sumDiag A B x = sumPair (A (sumLeft x)) (B (sumRight x)) := by
  rw [sumDiag, sumCol_ap, ha.mul_ap, hb.mul_ap]

theorem sumLeft_mul_sumDiag (A : COp I K) (B : COp J L) :
    sumLeft ⊚ sumDiag A B = A ⊚ sumLeft :=
  sumLeft_mul_sumCol ..

theorem sumRight_mul_sumDiag (A : COp I K) (B : COp J L) :
    sumRight ⊚ sumDiag A B = B ⊚ sumRight :=
  sumRight_mul_sumCol ..

theorem dag_sumDiag (A : COp I K) (B : COp J L) :
    (sumDiag A B)† = sumDiag A† B† := by
  rw [sumDiag, sumDiag, dag_sumCol, sumRow, sumCol, MatOp.dag_mul, MatOp.dag_mul,
    colFin_sumLeft.dag.mul_assoc, colFin_sumRight.dag.mul_assoc]

theorem rowFin_sumCol {A : COp K I} {B : COp K J} (ha : A.RowFin) (hb : B.RowFin) :
    (sumCol A B).RowFin :=
  (colFin_sumLeft.dag.mul ha).add (colFin_sumRight.dag.mul hb)

theorem rowFin_sumRow {A : COp I K} {B : COp J K} (ha : A.RowFin) (hb : B.RowFin) :
    (sumRow A B).RowFin :=
  (ha.mul rowFin_sumLeft).add (hb.mul rowFin_sumRight)

theorem rowFin_sumDiag {A : COp I K} {B : COp J L} (ha : A.RowFin) (hb : B.RowFin) :
    (sumDiag A B).RowFin :=
  rowFin_sumCol (ha.mul rowFin_sumLeft) (hb.mul rowFin_sumRight)

/-! ### Bounds -/

theorem mbd_sumLeft (w : Wt CIdx) : MBd w.fiber w.fiber (@sumLeft I J) 1 := by
  rw [MBd, sumLeft, MatOp.run_reindex]
  exact bd_reindex w.fiber inl_inj

theorem mbd_sumRight (w : Wt CIdx) : MBd w.fiber w.fiber (@sumRight I J) 1 := by
  rw [MBd, sumRight, MatOp.run_reindex]
  exact bd_reindex w.fiber inr_inj

theorem mbd_sumLeft_dag (w : Wt CIdx) : MBd w.fiber w.fiber (@sumLeft I J)† 1 := by
  rw [MBd, sumLeft, MatOp.run_dag, MatOp.run_reindex]
  exact bd_adj_reindex w.fiber inl_inj

theorem mbd_sumRight_dag (w : Wt CIdx) : MBd w.fiber w.fiber (@sumRight I J)† 1 := by
  rw [MBd, sumRight, MatOp.run_dag, MatOp.run_reindex]
  exact bd_adj_reindex w.fiber inr_inj

/-! ### Reality -/

section
variable [Swap I] [Swap J]
attribute [local instance] Swap.sum

theorem sumLeft_cbar (x : CField (I ⊕ J)) :
    sumLeft (cbar x) = cbar (sumLeft x) := by
  funext p
  rw [sumLeft_ap, cbar, cbar, Signed.bar_apply, Signed.bar_apply, sumLeft_ap]
  rfl

theorem sumRight_cbar (x : CField (I ⊕ J)) :
    sumRight (cbar x) = cbar (sumRight x) := by
  funext p
  rw [sumRight_ap, cbar, cbar, Signed.bar_apply, Signed.bar_apply, sumRight_ap]
  rfl

theorem cbar_sumPair (x : CField I) (y : CField J) :
    cbar (sumPair x y) = sumPair (cbar x) (cbar y) :=
  sum_ext (by rw [sumLeft_cbar, sumLeft_sumPair, sumLeft_sumPair])
    (by rw [sumRight_cbar, sumRight_sumPair, sumRight_sumPair])

end

/-! ### Scalar multipliers -/

section
variable [Period]

theorem reindex_mul_scalarOp {e : I → J} (he : Function.Injective e) (f : ESU → ℂ) :
    let R : COp J I := MatOp.reindex fun p => (p.1, e p.2)
    R ⊚ scalarOp f = scalarOp f ⊚ R := by
  classical
  refine MatOp.ext ?_
  rintro q ⟨k, j⟩
  rw [MatOp.reindex_mul_get, MatOp.mul_get]
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    have hc : (MatOp.reindex fun p : CIdx × I => (p.1, e p.2)).col (k, e i) = unit (k, i) := by
      funext p
      obtain ⟨l, i'⟩ := p
      simp only [MatOp.col_apply, MatOp.reindex_get, unit_apply, Prod.mk.injEq, he.eq_iff]
    rw [hc, MatOp.ap_unit, MatOp.col_apply]
    rw [scalarOp_eq, scalarOp_eq, matrixOp, matrixOp, Modes.mop_get, Modes.mop_get]
    simp only [scalarMat_apply, unit_apply, he.eq_iff]
  · have hc : (MatOp.reindex fun p : CIdx × I => (p.1, e p.2)).col (k, j) = 0 := by
      funext p
      rw [MatOp.col_apply, MatOp.reindex_get]
      exact unit_of_ne fun a => h ⟨p.2, congrArg Prod.snd a⟩
    rw [hc, MatOp.ap_zero, scalarOp_eq, matrixOp, Modes.mop_get]
    have hu : unit j (e q.2) = 0 := unit_of_ne fun a => h ⟨q.2, a⟩
    simp only [scalarMat_apply, hu, mul_zero, zero_mul]
    rw [show (fun _ : ESU => 0 : ESU → ℂ) = 0 from rfl, map_zero]
    rfl

theorem sumLeft_mul_scalarOp (f : ESU → ℂ) :
    @sumLeft I J ⊚ scalarOp f = scalarOp f ⊚ sumLeft :=
  reindex_mul_scalarOp Sum.inl_injective _

theorem sumRight_mul_scalarOp (f : ESU → ℂ) :
    @sumRight I J ⊚ scalarOp f = scalarOp f ⊚ sumRight :=
  reindex_mul_scalarOp Sum.inr_injective _

theorem scalarOp_sum (f : ESU → ℂ) :
    scalarOp (I := I ⊕ J) f = sumDiag (scalarOp f) (scalarOp f) :=
  sumCol_ext ((sumLeft_mul_scalarOp f).trans (sumLeft_mul_sumDiag ..).symm)
    ((sumRight_mul_scalarOp f).trans (sumRight_mul_sumDiag ..).symm)

end

theorem sumLeft_diag (d : CIdx × (I ⊕ J) → ℂ) (x) :
    sumLeft (MatOp.diag d x) =
      MatOp.diag (fun p => d (p.1, .inl p.2)) (sumLeft x) := by
  funext p; rw [sumLeft_ap, MatOp.diag_ap, MatOp.diag_ap, sumLeft_ap]

theorem sumRight_diag (d : CIdx × (I ⊕ J) → ℂ) (x) :
    sumRight (MatOp.diag d x) =
      MatOp.diag (fun p => d (p.1, .inr p.2)) (sumRight x) := by
  funext p; rw [sumRight_ap, MatOp.diag_ap, MatOp.diag_ap, sumRight_ap]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
