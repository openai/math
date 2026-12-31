module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Saturating clearance margins
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin

set_option autoImplicit false

open scoped Dominance Sat.Tactic
open Ep (K)

/-- To find a margin passing a test, it suffices to test with all positive power-small candidates.
Tests may be countable conjunctions of internal ones. -/
public lemma saturate {P : (ℋ ℝ) → Prop} (sat : Sat P)
    (h : ∀ x : ℋ ℝ, Ev (0 < x) → ¬ K.Lo 0 x → P x) :
    ∃ x : ℋ ℝ, Margin x ∧ Cv x 0 ∧ P x := /-impl-/ by
  have cv : Sat fun x : ℋ ℝ => Cv x 0 := by simp only [cv_zero_iff]; sati
  obtain ⟨x, lo, pos, good⟩ := (cv.and sat).small_unit K (by
    intro a ha
    exact ⟨cv_zero_iff.mpr (by dominance only [ha]), h _
      (by dominance only) (by dominance only [ha])⟩)
  exact ⟨x, ⟨pos, lo⟩, good⟩

/-- Internal-test case. -/
public lemma saturate_ev {P : ℋ (ℝ → Prop)}
    (h : ∀ x : ℋ ℝ, Ev (0 < x) → ¬ K.Lo 0 x → Ev (P x)) :
    ∃ x : ℋ ℝ, Margin x ∧ Cv x 0 ∧ Ev (P x) := /-impl-/
  Margin.saturate (.ev P) h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin
