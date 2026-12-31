module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SeeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Beacon
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.NearDark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkCapacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.AFExact

/-!
# Visibility of negative twists
-/


public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ}

variable {A : R.Bundle} {u : R.UnitForm} {q : (k.T w).Cut}

theorem NearDark.beacon [R.NeutralTensor] (h : k.NearDark F w u ((k.T w).sat q))
    (l : k.PenaltyLaws F w) (hc : (k.T w).Clear q)
    (hr : k.mult * (w + u.deg) ≤ rk q) : k.Beacon F w u q :=
  ⟨h.nonpos, hc, hr, fun ha ↦ h.obs l ha⟩

variable [R.Coherent]

namespace Beacon

variable (h : k.Beacon F w u q) (l : k.EyeLaws F w) (ha : A.Neutral)
include h l ha

private theorem capacity_le :
    k.mult * R.capacity w (A.dark u).obj ≤
      R.rk ((tRight A.obj).sub ((k.T w).sat q)).obj := by
  have e : R.rk ((tRight A.obj).sub ((k.T w).sat q)).obj =
      R.rk (((k.T w).sat q).obj ⊗ₒ A.obj) :=
    R.rk_range_of_monic ((R.exact_right _).map_monic ((k.T w).sat q).incl_monic)
  rw [e, R.rk_tensor, A.capacity_dark h.nonpos, ha.obj.capacity, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (R.rk_nonneg _)
  rw [mul_max_of_nonneg _ _ l.mult_pos.le, mul_zero]
  exact max_le (h.rank.trans h.clear.asRat.rk_at_sat.ge) (R.rk_nonneg _)

theorem eye_dark :
    k.eye F w (A.dark u) = (tRight A.obj).sub ((k.T w).sat q) :=
  l.eye_eq_of_ge (h.obs ha) (h.capacity_le l ha)

theorem perfect_dark : k.Perfect F w (A.dark u) :=
  l.perfect_of_ge (h.obs ha) (h.capacity_le l ha)

theorem retina_dark :
    k.retina F w A (A.dark u) = (tRight A.gen).sub q := by
  rw [retina, h.eye_dark l ha, ← Sb.tensor_top, Bundle.fiber_tensor,
    h.clear.asRat.fiber_sat, Bundle.fiber_top, Sb.tensor_top]

end Beacon

theorem Decodes.sees (h : k.Decodes F u) (l : k.Vision F) (ha : A.Neutral) :
    k.Sees F (A.dark u) := by
  apply Sees.of_perfect ha.obj
  filter_upwards [h.eventually, eventually_gt_atTop 0] with w h hw
  obtain ⟨q,h⟩ := h
  exact h.perfect_dark (l.law hw) ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
