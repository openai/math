module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Retina
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Maximum observations and cylinders

The eye always contains the cylinder of the eye.
Under perfect vision (rank bound sharp), equality holds.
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

namespace EyeLaws

variable {X Y : R.C} {S : Sb X}
    [R.Ambient] [DeviationAPI]
    (l : k.EyeLaws F w)

private theorem cap_cyl (hy : NeutralObj Y) (h : k.Perfect F w S) :
    k.mult * R.capacity w ((tRight Y).sub S).obj =
      R.rk ((tAssoc _ _ _).hom.push ((tRight Y).sub (k.eye F w S))).obj := by
  have := hy.isBundle
  rw [R.capacity_tRight, hy.capacity_tensor_left, ← mul_assoc,
    R.rk_push_of_monic (tAssoc ..).hom_monic, ← h, ← R.rk_tensor]
  exact (R.rk_range_of_monic ((R.exact_right Y).map_monic (k.eye F w S).incl_monic)).symm

include l

theorem perfect_tRight (hx : NeutralObj X) (hy : NeutralObj Y) (h : k.Perfect F w S) :
    k.Perfect F w ((tRight Y).sub S) :=
  l.perfect_of_ge ((l.obs hx S).tRight hy) (cap_cyl hy h).le

theorem eye_tRight (hx : NeutralObj X) (hy : NeutralObj Y) (h : k.Perfect F w S) :
    k.eye F w ((tRight Y).sub S) = (tAssoc _ _ _).hom.push ((tRight Y).sub (k.eye F w S)) :=
  l.eye_eq_of_ge ((l.obs hx S).tRight hy) (cap_cyl hy h).le

theorem retina_tRight {A B : R.Bundle} {S : Sb A.obj}
    (ha : A.Neutral) (hb : B.Neutral) (h : k.Perfect F w S) :
    k.retina F w (A.tensor B) ((tRight B.obj).sub S) =
      (tAssoc _ _ _).hom.push ((tRight B.gen).sub (k.retina F w A S)) := by
  rw [retina, retina, l.eye_tRight ha.obj hb.obj h,
      (((k.T w).tensor A).tensor B).fiber_push, Bundle.map_tAssoc_hom,
      ← Sb.tensor_top, Bundle.fiber_tensor, Bundle.fiber_top, Sb.tensor_top]

end EyeLaws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
