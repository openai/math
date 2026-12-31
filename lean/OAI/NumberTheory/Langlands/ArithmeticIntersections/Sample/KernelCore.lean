module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay
public import OAI.NumberTheory.Langlands.TimeGroup.Back

/-! Paper 1, `transfer:core-cut`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample

variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Uniform matching at selected germs, at sufficiently short depths. -/
def Matching (s : Sample P G) (A : R.Bundle) (X : TimeGroup G → A.Cut) : Prop :=
  ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (z : TimeGroup G) (γ : ReturnGerm P), γ.Selected s →
    ∀ {b : ℝ}, 0 < b → b ≤ c * scale z →
      γ.distance A b (fun _ => X z) (fun n => X (z * (γ.theta s)⁻¹ * tauBack n)) ≤ b * ε

/-- Core family. Includes neutrality. -/
structure IsCoreFamily (s : Sample P G) (A : R.Bundle) (X : TimeGroup G → A.Cut) : Prop where
  neutral : A.Neutral
  visible (z : TimeGroup G) : A.Visible (X z)
  continuous : Continuous X
  cheap (z : TimeGroup G) : A.Cheap (fun n => X (z * tauBack n))
  matching : s.Matching A X

/-- Core cut. Includes neutrality. -/
def Core (s : Sample P G) (A : R.Bundle) (X : A.Cut) : Prop :=
  ∃ F, s.IsCoreFamily A F ∧ F 1 = X

/-- Rational core cut. -/
def Code (s : Sample P G) (A : R.Bundle) (X : A.Cut) : Prop :=
  s.Core A X ∧ A.Rational X

open Classical in
/-- Right action on core cuts (bottom if not core). -/
def act (s : Sample P G) (A : R.Bundle) (z : TimeGroup G) (X : A.Cut) : A.Cut :=
  if h : s.Core A X then h.choose z else ⊥

variable {s : Sample P G} {A : R.Bundle} {F : TimeGroup G → A.Cut} {X : A.Cut}

lemma IsCoreFamily.core_one (h : s.IsCoreFamily A F) : s.Core A (F 1) :=
  ⟨F, h, rfl⟩

lemma Core.family (h : s.Core A X) : s.IsCoreFamily A (fun z => s.act A z X) := by
  simpa only [act, dite_eq_left h] using h.choose_spec.1

lemma Core.act_one (h : s.Core A X) : s.act A 1 X = X := by
  rw [act, dite_eq_left h]
  exact h.choose_spec.2

lemma Core.neutral (h : s.Core A X) : A.Neutral := h.family.neutral

lemma Core.visible (h : s.Core A X) : A.Visible X := by
  simpa only [h.act_one] using h.family.visible 1

lemma Core.continuous (h : s.Core A X) : Continuous (fun z => s.act A z X) :=
  h.family.continuous

lemma Core.cheap (h : s.Core A X) : A.Cheap (fun n => s.act A (tauBack n) X) := by
  simpa only [one_mul] using h.family.cheap 1

lemma Code.core (h : s.Code A X) : s.Core A X := h.1
lemma Code.rational (h : s.Code A X) : A.Rational X := h.2

lemma Matching.translate (h : s.Matching A F) (y : TimeGroup G) :
    s.Matching A (fun z => F (y * z)) := by
  intro ε hε
  obtain ⟨c, hc, h⟩ := h ε hε
  refine ⟨c * scale y, mul_pos hc (scale_pos _), ?_⟩
  intro z γ hγ b hb hbc
  have hbc' : b ≤ c * scale (y * z) := by rw [scale_mul, ← mul_assoc]; exact hbc
  simpa only [mul_assoc] using h (y * z) γ hγ hb hbc'

variable [IsTopologicalGroup G]

lemma IsCoreFamily.translate (h : s.IsCoreFamily A F) (y : TimeGroup G) :
    s.IsCoreFamily A (fun z => F (y * z)) where
  neutral := h.neutral
  visible _ := h.visible _
  continuous := h.continuous.comp (continuous_const.mul continuous_id)
  cheap z := by simpa only [mul_assoc] using h.cheap (y * z)
  matching := h.matching.translate y

lemma IsCoreFamily.core (h : s.IsCoreFamily A F) (y : TimeGroup G) : s.Core A (F y) := by
  simpa only [mul_one] using (h.translate y).core_one

lemma Core.act_core (h : s.Core A X) (y : TimeGroup G) : s.Core A (s.act A y X) :=
  h.family.core y

end Sample

end OAI.NumberTheory.Langlands.ArithmeticIntersections
