module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Cage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.Sb.BoxPlusPull

/-!
# Raw leakage at a slot

We can bound debt by χ of the actual defect (image modulo constraint).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith
open scoped Ac

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  (k : KernelSource R G) (w : ℝ) (f : Profile G) {X : R.C}

/-- The image in the slot times the quotient. -/
def slotDefect (S : Sb X) (U : Sb ((k.T w).obj ⊗ₒ X)) : Sb ((k.slot w f).obj ⊗ₒ S.quot) :=
  (k.slotProj w f ⊗ₐ S.proj).push U

theorem cage_ker (S : Sb X) :
    k.cage w f S = (k.slotProj w f ⊗ₐ S.proj).ker :=
  Sb.boxPlus_eq_ker _ _

theorem owes_slotDefect (ν : ℝ) (S : Sb X) (U : Sb ((k.T w).obj ⊗ₒ X)) :
    R.Owes ν U (k.cage w f S) (R.chi ν (k.slotDefect w f S U).obj) :=
  ⟨U ⊓ _, inf_le_left, inf_le_right, by rw [slotDefect, R.chi_push, cage_ker]⟩

theorem fiber_cage (A : R.Bundle) (h : (k.T w).Rational (k.ker w f)) (S : Sb A.obj) :
    ((k.T w).tensor A).fiber (k.cage w f S) = (k.ker w f).boxPlus (A.fiber S) := by
  simp only [cage, Sb.boxPlus, ← Sb.tensor_top, ← Sb.top_tensor]
  rw [Bundle.fiber_sup, Bundle.fiber_tensor, Bundle.fiber_tensor,
    Bundle.fiber_top, Bundle.fiber_top, h.fiber_sat]

theorem rk_slotDefect (A : R.Bundle) (h : (k.T w).Rational (k.ker w f))
    (S : Sb A.obj) (U : Sb (((k.T w).tensor A).obj)) :
    R.rk (k.slotDefect w f S U).obj =
      gap (((k.T w).tensor A).fiber U) ((k.ker w f).boxPlus (A.fiber S)) := by
  rw [slotDefect, R.rk_push, ← cage_ker, ← fiber_cage k w f A h S, gap, ← Bundle.fiber_inf,
    ← ((k.T w).tensor A).rank_fiber, ← ((k.T w).tensor A).rank_fiber]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
