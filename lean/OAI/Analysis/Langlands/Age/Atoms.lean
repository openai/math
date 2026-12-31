module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
public import OAI.Analysis.Langlands.Age.Score

/-!
# Atomic formula for a score
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped OAI.Analysis.Langlands.Frobenius

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- P1 sample of the signal. -/
def sample (f : Age G) (X : UDual G) (t : ℝ) : X.Mat :=
  _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample (fun z => f.sig z) X t

/-- Atomic energy coefficient (contributes twice-energy). -/
def atom (Z : UDual G → Measure ℝ) (f : Age G) (X : UDual G) (t : ℝ) : ℝ :=
  (Z X).real {t} * ‖sample f X t‖ ^ 2

lemma atom_nonneg (Z : UDual G → Measure ℝ) (f : Age G) (X : UDual G) (t : ℝ) :
    0 ≤ atom Z f X t := mul_nonneg measureReal_nonneg (sq_nonneg _)

/-- The score realizes the atomic energies. -/
def Score.Atoms (M : Score G) (Z : UDual G → Measure ℝ) : Prop :=
  ∀ f : Age G, HasSum (Function.uncurry (atom Z f)) (‖M.vec f‖ ^ 2)

end OAI.Analysis.Langlands.Age

