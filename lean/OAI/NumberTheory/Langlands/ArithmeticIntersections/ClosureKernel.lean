module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests

/-!
Proof closure target: KernelAPI.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem KernelAPI.proved : KernelAPI := by
  let := CoreAPI.proved
  let := GermAPI.proved
  let := SuccessiveAPI.proved
  let := UpperAPI.proved
  exact KernelAPI.of_tests

open _root_.MeasureTheory TimeGroup

/-- Strengthening of the rectangle criterion: null exceptions allowed.
No lower semicontinuity needed. -/
theorem KernelSource.Good.rectangle_ae
    {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [Group G] [IsTopologicalGroup G] [CompactSpace G]
      [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    {k l : KernelSource R G} (hk : k.Good s m) (hl : l.Good s m)
    {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) {f a b : Profile G}
    (h : ∀ᵐ y ∂(kappa G), ∀ᵐ x ∂(kappa G), 0 < a x → 0 < b y →
        a x + b y / scale (x*y⁻¹) ≤ f (x*y⁻¹)) :
    k.diagonal l s w v f ≤ (k.ker w a).boxPlus (l.ker v b) ∧
    ∀ M N, k.diagonal l s w v f ⊓ (k.ker w M).tensor (l.ker v N) ≤
      (k.ker w (M + a)).boxPlus (l.ker v (N + b)) := by
  let := CoreAPI.proved
  let := GermAPI.proved
  let := SuccessiveAPI.proved
  let := UpperAPI.proved
  exact ⟨hk.diag_rect hl hw hv h,hk.masked_rect hl hw hv h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
