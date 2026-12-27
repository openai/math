module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Term
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Score laws, traces and metric quantities

We give the definitions. See subsequent files for existence/uniqueness and formulas.
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FlagsCore`, `.Levels`, `.Add` and `.Term` are also imported here.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory

namespace BSD.P2.Score
open SharedCat

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]

section Pick
variable {α : Type*} [MeasurableSpace α] (P : Measure α → Prop)

open Classical in
private def pickFinite : Measure α :=
  if h : ∃ μ, IsFiniteMeasure μ ∧ P μ then h.choose else 0

private lemma finite_pickFinite : IsFiniteMeasure (pickFinite P) := by
  unfold pickFinite
  split
  case isTrue h => exact h.choose_spec.1
  case isFalse => infer_instance

private lemma pickFinite_spec (h : ∃ μ, IsFiniteMeasure μ ∧ P μ) : P (pickFinite P) := by
  simpa [pickFinite, h] using h.choose_spec.2

end Pick

variable (f g : Score L)

/-- Distribution by upper-level lengths (in the complete gap setting). -/
def law : Measure ℝ := pickFinite fun μ => ∀ a, μ.real (Ici a) = size (f.level a)

/-- Pair law by intersection lengths (in the complete gap setting). -/
def pair : Measure (ℝ × ℝ) :=
  pickFinite fun μ => ∀ a b, μ.real (Ici a ×ˢ Ici b) = size (f.level a ⊓ g.level b)


instance : IsFiniteMeasure f.law := finite_pickFinite _
instance : IsFiniteMeasure (f.pair g) := finite_pickFinite _

theorem law_spec_of_exists
    (h : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ a, μ.real (Ici a) = size (f.level a)) :
    ∀ a, f.law.real (Ici a) = size (f.level a) :=
  pickFinite_spec _ h

theorem pair_spec_of_exists
    (h : ∃ μ : Measure (ℝ × ℝ), IsFiniteMeasure μ ∧
      ∀ a b, μ.real (Ici a ×ˢ Ici b) = size (f.level a ⊓ g.level b)) :
    ∀ a b, (f.pair g).real (Ici a ×ˢ Ici b) = size (f.level a ⊓ g.level b) :=
  pickFinite_spec _ h

@[expose] section

def L1 : Prop := Integrable id f.law

def L2 : Prop := MemLp id 2 f.law

def trace : ℝ := ∫ x, x ∂f.law

def inner : ℝ := ∫ z, z.1 * z.2 ∂(f.pair g)

/-- Integrated gap (`L1` scores). -/
def d₁ : ℝ := ∫ a, dist (f.level a) (g.level a)

def d₂ : ℝ := Real.sqrt (∫ z, (z.1 - z.2)^2 ∂(f.pair g))

end

end BSD.P2.Score

end OAI.NumberTheory.BirchSwinnertonDyer
