module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Widen
public import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Elementary laws for panel widening
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

variable {R : Arith} {A : R.Bundle}

instance : TopologicalLattice A.Panel := RankMetric.topologicalLattice _

instance : OrderClosedTopology A.Panel := RankMetric.orderClosedTopology _

/-- Colength. -/
@[expose] noncomputable def colen (x : A.Panel) : ℝ := A.deg - rk x

theorem colen_eq (x : A.Panel) : x.colen = gap ⊤ x := by
  rw [gap, top_inf_eq, Panel.rk_top, colen]

theorem colen_nonneg (x : A.Panel) : 0 ≤ x.colen := by
  rw [colen_eq]
  exact gap_nonneg _ _

theorem colen_anti : Antitone (colen (A := A)) :=
  fun _ _ h => sub_le_sub_left (rk_mono h) _

@[simp] theorem colen_top : (⊤ : A.Panel).colen = 0 := by simp [colen_eq]

theorem gap_colen (x y : A.Panel) : gap x y = y.colen - (x ⊔ y).colen := by
  rw [gap_eq, colen, colen]
  ring

namespace Bound

variable [IsDense R] {x y : A.Panel} (h : x.Bound)
include h

theorem widen_bot : x.widen ⊥ = x := by
  rw [h.widen_of_rat A.rational_bot, sat_bot, ← sb_inj, sb_adjoin, sup_bot_eq]

theorem widen_top : x.widen ⊤ = ⊤ := by
  rw [h.widen_of_rat A.rational_top, sat_top, ← sb_inj, sb_adjoin, sup_top_eq, sb_top]

theorem cost_bot : x.cost ⊥ = 0 := by rw [cost, h.widen_bot, sub_self]
theorem cost_top : x.cost ⊤ = x.colen := by rw [cost, h.widen_top, rk_top, colen]

variable [FormComplete R]

theorem monotone_widen : Monotone x.widen := by
  obtain ⟨c,hc⟩ := h
  intro X Y h
  apply gap_nonpos.mp
  apply (gap_widen_le hc X Y).trans
  rw [gap_eq_zero.mpr h, mul_zero]

theorem monotone_cost : Monotone x.cost :=
  fun _ _ k => sub_le_sub (rk_mono (h.monotone_widen k)) le_rfl

theorem le_widen (X : A.Cut) : x ≤ x.widen X :=
  h.widen_bot.ge.trans (h.monotone_widen bot_le)

theorem widen (X : A.Cut) : (x.widen X).Bound := h.mono (h.le_widen X)

theorem widen_eq (k : x ≤ y) (X : A.Cut) : y.widen X = x.widen X ⊔ y := by
  refine A.dense.denseRange_val.induction_on X
    (isClosed_eq (h.mono k).continuous_widen (h.continuous_widen.sup continuous_const))
    (fun i => ?_)
  rw [(h.mono k).widen_of_rat i.2, h.widen_of_rat i.2, ← sb_inj, sb_sup, sb_adjoin, sb_adjoin,
    sup_right_comm x.sb, sup_eq_right.mpr (sb_le_sb.mpr k)]

theorem widen_le (k : x ≤ y) (X : A.Cut) : x.widen X ≤ y.widen X :=
  le_sup_left.trans_eq (h.widen_eq k X).symm

theorem cost_eq (k : x ≤ y) (X : A.Cut) : y.cost X = gap (x.widen X) y := by
  rw [cost, h.widen_eq k, gap_eq]

theorem cost_nonneg (X : A.Cut) : 0 ≤ x.cost X := by
  rw [h.cost_eq le_rfl]
  exact gap_nonneg _ _

theorem cost_anti (k : x ≤ y) (X : A.Cut) : y.cost X ≤ x.cost X := by
  rw [h.cost_eq k, h.cost_eq le_rfl]
  exact gap_anti_right k _

variable (k : y.Bound)
include k

theorem gap_widen (X : A.Cut) : gap (x.widen X) (y.widen X) ≤ gap x y := by
  let z := (x ⊓ y).widen X
  rw [(h.inf k).widen_eq inf_le_left, (h.inf k).widen_eq inf_le_right]
  have e := gap_sup_add_gap_inf z x z y
  rw [gap_self, zero_add] at e
  exact (le_add_of_nonneg_right (gap_nonneg ..)).trans e

theorem cost_sub (X : A.Cut) : y.cost X - x.cost X ≤ gap x y := by
  rw [(h.inf k).cost_eq inf_le_right, (h.inf k).cost_eq inf_le_left]
  exact sub_le_iff_le_add'.mpr (gap_triangle ..)

end Bound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
