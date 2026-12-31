module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Laws

/-!
# Samples agreeing on germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample

open scoped Ac

open ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]

/-- Identical germ behavior. -/
structure SameGerms (s t : Sample P G) : Prop where
  selected (γ : ReturnGerm P) : γ.Selected s ↔ γ.Selected t
  theta (γ : ReturnGerm P) : γ.theta s = γ.theta t

namespace SameGerms

variable {s t : Sample P G} (h : s.SameGerms t)

include h

theorem matching (A : R.Bundle) : s.Matching A = t.Matching A := by
  funext F
  simp only [Matching, h.selected, h.theta]

theorem family (A : R.Bundle) : s.IsCoreFamily A = t.IsCoreFamily A := by
  funext F
  apply propext
  constructor
  · intro k; exact { k with matching := h.matching _ ▸ k.matching }
  · intro k; exact { k with matching := (h.matching _).symm ▸ k.matching }

theorem core (A : R.Bundle) : s.Core A = t.Core A := by
  unfold Core
  rw [h.family]

theorem act (A : R.Bundle) : s.act A = t.act A := by
  unfold Sample.act Core
  rw [h.family]

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem laws {k : KernelSource R G} {m} (hs : k.Laws s m) : k.Laws t m :=
  { hs with
    contact := by
      simpa only [KernelSource.Contact, h.selected, h.theta] using hs.contact }

theorem sections (k : KernelSource R G) (w : ℝ) (A : R.Bundle) :
    k.sections s w A = k.sections t w A := by
  unfold KernelSource.sections KernelSource.IsSection KernelSource.test
  rw [h.act]

end SameGerms
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample
