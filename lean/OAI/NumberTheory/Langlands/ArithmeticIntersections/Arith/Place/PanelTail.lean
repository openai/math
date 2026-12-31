module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.WidenOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ArithTail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Turning a panel interval into tail-window predicates

For full-rank subobjects containing the denominator, reduction is
lattice-faithful and preserves colength. Moreover its interaction
with widening (adjoining a generic, possibly irrational, cut) is
precisely via specialization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place) {d : ℝ} {A : R.Bundle} {x y : A.Panel}

def panelTail (d : ℝ) (x : A.Panel) : Sb (v.tail d A.obj) :=
  (v.tail d).sub x.sb

theorem sub_tail_eq {X} (d : ℝ) (U : Sb X) :
    (v.tail d).sub U = (v.cutTail d X).push U := by
  unfold AF.sub
  rw [← (v.cutTail_epic d U.obj).range_seq, ← cutTail_nat, Mor.range_seq, Sb.range_incl]

theorem ker_cutTail (hd : 0 ≤ d) (A : R.Bundle) :
    (v.cutTail d A.obj).ker = A.shadow (A.form.shift v (-d)) := by
  rw [← range_lower v (neg_nonpos.mpr hd)]
  exact (v.cutTail_exact hd A.obj).range.symm

theorem panelTail_sup (d : ℝ) (x y : A.Panel) :
    v.panelTail d (x ⊔ y) = v.panelTail d x ⊔ v.panelTail d y := by
  unfold panelTail
  simp only [sub_tail_eq, Bundle.Panel.sb_sup, Mor.push_sup]

theorem panelTail_inf (x : A.Panel) (hy : (v.cutTail d A.obj).ker ≤ y.sb) :
    v.panelTail d (x ⊓ y) = v.panelTail d x ⊓ v.panelTail d y := by
  simp only [panelTail, sub_tail_eq, Bundle.Panel.sb_inf]
  rw [← Mor.push_inf_pull, Mor.pull_push, sup_eq_left.mpr hy]

theorem panelTail_diff (hx : (v.cutTail d A.obj).ker ≤ x.sb)
    (hy : (v.cutTail d A.obj).ker ≤ y.sb) :
    rk (v.panelTail d x) - rk (v.panelTail d y) = rk x - rk y := by
  simp only [rk_sb, panelTail, sub_tail_eq, R.deg_push,
    inf_eq_right.mpr hx, inf_eq_right.mpr hy, sub_sub_sub_cancel_right, Bundle.Panel.rk_eq]

theorem panelTail_colen (hx : (v.cutTail d A.obj).ker ≤ x.sb) :
    R.deg (v.tail d A.obj) - rk (v.panelTail d x) = x.colen := by
  have htop : v.panelTail d (⊤ : A.Panel) = ⊤ := by
    rw [panelTail, Bundle.Panel.sb_top, AF.sub_top]
  rw [← rk_sb_top, ← htop, v.panelTail_diff (by simp) hx, Bundle.Panel.rk_top]
  rfl

theorem panelTail_gap (x : A.Panel) (hy : (v.cutTail d A.obj).ker ≤ y.sb) :
    gap (v.panelTail d x) (v.panelTail d y) = gap x y := by
  rw [gap_eq, gap_eq, ← panelTail_sup,
    v.panelTail_diff (hy.trans (by simp)) hy]

theorem panelTail_lipschitzOn (A : R.Bundle) :
    LipschitzOnWith 1 (v.panelTail d) {x : A.Panel | (v.cutTail d A.obj).ker ≤ x.sb} := by
  intro x hx y hy
  rw [ENNReal.coe_one, one_mul]
  exact le_of_eq (by simp only [edist_dist, dist_eq_rdist, rdist, v.panelTail_gap x hy, v.panelTail_gap y hx])

attribute [local instance] RankMetric.topologicalLattice

theorem panelTail_widen [IsDense R] [FormComplete R]
    (s : Specialization v) [s.Good]
    (hx : (v.cutTail d A.obj).ker ≤ x.sb) (h : x.Bound) (X : A.Cut) :
    v.panelTail d (x.widen X) = v.panelTail d x ⊔ s.sp (-d) 0 A X := by
  have cont : Continuous (fun X => v.panelTail d (x.widen X)) :=
    (v.panelTail_lipschitzOn A).continuousOn.comp_continuous h.continuous_widen
      (fun X => hx.trans (Bundle.Panel.sb_le_sb.mpr (h.le_widen X)))
  refine A.dense.denseRange_val.induction_on X
    (isClosed_eq cont (continuous_const.sup (s.continuous_sp ..)))
    (fun i => ?_)
  rw [h.widen_of_rat i.2, s.sp_eq_spRat _ _ i.2]
  unfold panelTail
  rw [Bundle.Panel.sb_adjoin, (v.reduce_rightExact _ _).sub_sup]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
