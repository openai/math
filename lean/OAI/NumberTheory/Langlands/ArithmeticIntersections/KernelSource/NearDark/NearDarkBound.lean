module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.NearDark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkCapacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Rank bound in the near-through criterion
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

variable [R.NeutralTensor] [R.Coherent]

theorem NearDark.bound [F.NeBot] {u : R.UnitForm} {U : Sb (k.T w).obj}
    (h : k.NearDark F w u U) (l : k.PenaltyLaws F w) :
    R.rk U.obj ≤ k.mult * max (w + u.deg) 0 := by
  have hn : R.unit.Neutral := NeutralTensor.unit
  have b := l.bound (h.obs l hn)
  have hr : R.rk ((tRight R.unit.obj).sub U).obj = R.rk U.obj * R.rk R.unit.obj :=
    (R.rk_range_of_monic ((R.exact_right _).map_monic U.incl_monic)).trans (R.rk_tensor ..)
  have e : R.rk R.unit.obj = 1 := R.unit.rank_eq_rk.symm.trans R.rank_unit
  rwa [hr, R.unit.capacity_dark h.nonpos, hn.obj.capacity, e, mul_one, mul_one] at b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
