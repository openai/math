module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SeeBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RetinaSection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.AimRegular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Visibility prerequisites from a good kernel source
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

namespace Good

variable [T2Space G] [SecondCountableTopology G] [R.Ambient] [KernelAPI]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    (hk : k.Good s m) (hF : F ≤ k.focusing 1 1)

include hk hF

theorem focus_width (hw : 0 < w) : F ≤ k.focusing w 1 := by
  rwa [hk.regular.focusing_eq hw zero_lt_one]

variable [PenaltyAPI] [F.NeBot]

theorem vision : k.Vision F :=
  ⟨fun hw ↦ hk.eyeLaws hw (hk.focus_width hF hw),
    fun hw ↦ (Bundle.rank_eq_rk _).symm.trans (hk.source.rank hw.le)⟩

theorem sees_sat {A : R.Bundle} {S : A.Cut} (hs : s.Core A S) (hr : A.Rational S) :
    k.Sees F (A.sat S) := by
  apply Sees.of_perfect hs.neutral.obj
  filter_upwards [eventually_gt_atTop 0] with w hw
  exact hk.perfect_sat hw (hk.focus_width hF hw) hs hr

end Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
