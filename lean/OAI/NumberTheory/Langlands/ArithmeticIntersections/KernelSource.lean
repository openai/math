module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource
public import OAI.NumberTheory.Langlands.Profile.Basic

/-! Width-by-profile kernels (data), cf. P1 §23.7. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

/-- Sources equipped with kernels indexed by profiles.
All widths real; only nonnegative widths subject to axioms (see `KernelSource.Good`). -/
structure KernelSource (R : Arith) (G : Type) [TopologicalSpace G] [MeasurableSpace G]
    extends TapeSource R where
  ker (w : ℝ) : Profile G → (T w).Cut

namespace KernelSource

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G] (k : KernelSource R G)

/-- Height in normalized units (i.e. divided by multiplier). -/
def height (w : ℝ) (f : Profile G) : ℝ≥0∞ :=
  if 0 ≤ w then (-(k.T w).d (k.ker w f)).toENNReal / ENNReal.ofReal k.mult else 0

lemma height_of_neg {w : ℝ} (hw : w < 0) (f : Profile G) : k.height w f = 0 :=
  ite_eq_right hw.not_ge

lemma height_of_nonneg {w : ℝ} (hw : 0 ≤ w) (f : Profile G) :
    k.height w f = (-(k.T w).d (k.ker w f)).toENNReal / ENNReal.ofReal k.mult :=
  ite_eq_left hw

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
