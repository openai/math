module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Contact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay

/-! Inputs for Paper 1's kernel theorem, other than sample validity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

/-- Rank laws. Implies metric control and vanishing criterion. -/
structure RankLaws (k : KernelSource R G) : Prop where
  source : k.toTapeSource.Valid
  rk_ker : ∀ {w : ℝ}, 0 ≤ w → ∀ f, rk (k.ker w f) = k.mult * max (w - f.mass) 0
  ker_sup : ∀ {w : ℝ}, 0 ≤ w → ∀ f g, k.ker w (f ⊔ g) = k.ker w f ⊓ k.ker w g

/-- Remaining inputs: visibility, cheap shifts, concentration and germ contact. -/
structure Laws (k : KernelSource R G) {P : PrimePlaces R} (s : Sample P G) (m : ℝ) : Prop
    extends RankLaws k where
  visible : ∀ {w : ℝ}, 0 ≤ w → ∀ f, (k.T w).Visible (k.ker w f)
  cheap : ∀ {w : ℝ}, 0 ≤ w → ∀ f : Profile G,
    (k.T w).Cheap (fun n => k.ker w (f.right (tauBack n)))
  canFocus : k.CanFocus
  contact : k.Contact s m

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
