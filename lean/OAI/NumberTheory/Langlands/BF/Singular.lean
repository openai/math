module

public import OAI.NumberTheory.Langlands.BF.BFBound
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.Probability.Langlands.ProbabilityDefs

/-!
# Local singular numbers

Calls are lengths of reduced images, after shifting to an integral arrow.
See P1 measurements:D:singular. Here we use the central local formalism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BF

open Probability.Langlands

open MeasureTheory

variable {C : Ac} [Abel C] [Tau C] (ℓ : Length C ℝ)
section
variable {A B : FB C} (f : Mor (bd C A) (bd C B))

/-- The call description determining singular numbers of a bounded arrow. -/
structure IsSingLaw (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  ceiling {b} (h : Bound f b) : μ (Set.Ioi b) = 0
  call {b} (h : Bound f b) (t : ℝ) :
    callPayoff μ t = ℓ.rk ((win (b-t)).map h.lift)

end

variable {X Y : BF C} (f : Mor X Y)

open Classical in
def singLaw : Measure ℝ :=
  if h : ∃ μ, IsSingLaw (A := rep X) (B := rep Y) ℓ f μ then h.choose else 0

theorem isSingLaw_of_exists
    (h : ∃ μ, IsSingLaw (A := rep X) (B := rep Y) ℓ f μ) :
    IsSingLaw (A := rep X) (B := rep Y) ℓ f (singLaw ℓ f) := by
  rw [singLaw, dite_eq_left h]
  exact h.choose_spec

instance : IsFiniteMeasure (singLaw ℓ f) := by
  unfold singLaw
  split
  · rename_i h; exact h.choose_spec.finite
  · infer_instance

end OAI.NumberTheory.Langlands.BF
