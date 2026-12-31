module

public import OAI.NumberTheory.Langlands.Panel
public import OAI.NumberTheory.Langlands.AF.AFDefs
public import OAI.NumberTheory.Langlands.CarryDefs

/-!
# Evaluating book points on a layout

We represent a family of book points in a layout by a single actual scored flag on
the central object. Different layouts can then be compared in a common cone. Intended
when the layout has small defect; fundamental estimates compare this flag with the
direct sum of the indicated book flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

variable {Ω : Type} {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]

/-- Per-unit-length amplitude. -/
def amp (P : Panel Ω C D) (z : BookPoint Ω) : ℝ :=
  Real.sqrt (P.rate * z.energy)

variable [LengthComplete D] {X : C} {ι : Type*}

/-- Actual score on a split layout. We use it for finite index sets. -/
def mix (P : Panel Ω C D) (S : Split X ι) (x : ι → BookPoint Ω) : Score2 (Sb (P.J X)) := by
  letI : Nonempty (Score2 (Sb (P.J X))) := ⟨0⟩
  exact Classical.epsilon fun g =>
    ∀ t, g.ge t = ⨆ i, P.J.sub (S.block i) ⊓ P.slice X (x i) t

/-- Actual score in the center, approximating the mixed score of the layout. -/
def eval (P : Panel Ω C D) (L : Layout X ι) (x : ι → BookPoint Ω) : Score2 (Sb (P.J X)) :=
  (P.J.relMap L.pack).carry (P.mix L.split x)


/-- Uniform amplitude bound. -/
def Calm (P : Panel Ω C D) (x : ι → BookPoint Ω) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ i, P.amp (x i) ≤ A

/-- Large universal constant for finite-stage estimates. -/
def evalConst : ℝ := 10 ^ 30

theorem evalConst_pos : 0 < evalConst :=
  pow_pos (by norm_num) _

end OAI.NumberTheory.Langlands.Panel

namespace OAI.NumberTheory.Langlands.Layout

variable {C : Ac} [Abel C] [Measured C] {X : C} {ι : Type*}

/-- Conditions for finite evaluation estimates with error parameter `η`. -/
structure Fine (L : Layout X ι) (η : ℝ) : Prop where
  pos : 0 < η
  one : η ≤ 1
  size : len C X ≤ 16
  defect : L.defect (len C) ≤ η ^ 4

end OAI.NumberTheory.Langlands.Layout
