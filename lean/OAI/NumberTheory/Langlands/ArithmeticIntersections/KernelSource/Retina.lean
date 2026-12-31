module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.EyeLaws.EyeOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Generic fiber of the maximum observation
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

variable {A B : R.Bundle}

theorem rk_retina (k : KernelSource R G) (F : Filter (Profile G)) (w : ℝ)
    (A : R.Bundle) (S : Sb A.obj) :
    rk (k.retina F w A S) = R.rk (k.eye F w S).obj :=
  ((k.T w).tensor A).rank_fiber _

theorem Perfect.rk_retina (A : R.Bundle) {S : Sb A.obj} (h : k.Perfect F w S) :
    rk (k.retina F w A S) = k.mult * R.capacity w S.obj :=
  (k.rk_retina ..).trans h

namespace EyeLaws

variable (l : k.EyeLaws F w)
include l

theorem retina_mono (ha : A.Neutral) : Monotone (k.retina F w A) :=
  fun _ _ h ↦ ((k.T w).tensor A).monotone_fiber (l.mono ha.obj h)

theorem retina_bot [R.Coherent] (ha : A.Neutral) : k.retina F w A ⊥ = ⊥ := by
  rw [retina, l.eye_bot ha.obj, Bundle.fiber_bot]

variable [R.NeutralTensor]

theorem clear_retina (ha : A.Neutral) (S : Sb A.obj) :
    ((k.T w).tensor A).Clear (k.retina F w A S) :=
  (l.tape.tensor ha).clear_of_neutral (l.neutral ha.obj S) rfl

theorem sat_retina (ha : A.Neutral) (S : Sb A.obj) :
    ((k.T w).tensor A).sat (k.retina F w A S) = k.eye F w S :=
  ((l.tape.tensor ha).isSat_of_neutral (l.neutral ha.obj S) rfl).sat_eq

theorem retina_top (ha : A.Neutral) : k.retina F w A ⊤ = ⊤ := by
  rw [retina, l.eye_top ha.obj, Bundle.fiber_top]

theorem retina_inf (ha : A.Neutral) (S T : Sb A.obj) :
    k.retina F w A (S ⊓ T) = k.retina F w A S ⊓ k.retina F w A T := by
  rw [retina, l.eye_inf ha.obj]
  exact Bundle.fiber_inf ..

theorem retina_pull (ha : A.Neutral) (hb : B.Neutral)
    (f : Mor A.obj B.obj) (T : Sb B.obj) :
    k.retina F w A (f.pull T) =
      ((k.T w).gen ◁ₐ A.map B f).pull (k.retina F w B T) := by
  rw [retina, l.eye_pull ha.obj hb.obj, Bundle.fiber_pull _ ((k.T w).tensor B),
      Bundle.map_tensor, Bundle.map_aid, retina]

theorem retina_of_neutral [R.Coherent] {S : Sb A.obj}
    (ha : A.Neutral) (h : NeutralObj S.obj) :
    k.retina F w A S = (tLeft (k.T w).gen).sub (A.fiber S) := by
  rw [retina, l.eye_of_neutral ha.obj h, ← Sb.top_tensor, Bundle.fiber_tensor,
    Bundle.fiber_top, Sb.top_tensor]

end EyeLaws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
