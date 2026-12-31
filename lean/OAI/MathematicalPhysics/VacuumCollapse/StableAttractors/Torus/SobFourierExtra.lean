module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd

/-! Additional definitions for regularity of periodic distributions. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory

variable {d : ℕ}

/-- Iterated distributional derivative. -/
def dps (w : List (Fin d)) (u : D d) : D d := w.foldr dp u

/-- Represented by a periodic C^k function with that bound. -/
def CBdD (k : ℕ) (u : D d) (r : ℝ) : Prop :=
  ∃ f, Per f ∧ CBd k f r ∧ fc f = u

/-- A physical-space representative. Continuous periodic if possible, else
a choice of periodic L² representative if possible, else zero.
(`syn` is for the case of absolutely summable coefficients.) -/
def reprD (u : D d) : X d → ℂ := by
  classical
  exact
    if h : ∃ f, Per f ∧ Continuous f ∧ fc f = u then h.choose
    else if h : ∃ f, Per f ∧ MemLp f 2 (μ d) ∧ fc f = u then h.choose
    else 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
