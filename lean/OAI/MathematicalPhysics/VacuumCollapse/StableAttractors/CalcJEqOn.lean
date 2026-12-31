module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Equality through jet orders from equality on a region
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι]
  {x : E} {f g : E → F} {s : Set E} {k : ℕ∞}

theorem JEq.of_eqOn (hf : CAt k f x) (hg : CAt k g x)
    (hx : x ∈ closure (interior s)) (h : EqOn f g s) :
    JEq x k f g :=
  JEq.of_closure hf hg (closure_mono (interior_mono (fun _ hy => h hy)) hx)

variable {u : ℋ (E → F)} {y : ℋ E}

theorem CvJet.jeq_limit (h : CvJet k u y f x) (e : JEq x k f g) :
    CvJet k u y g x :=
  ⟨h.uc, e.right, fun w hw => by rw [← e.jets w hw]; exact h.cv w hw⟩

theorem CvJet.eqOn_limit (h : CvJet k u y f x) (hg : CAt k g x)
    (hx : x ∈ closure (interior s)) (e : EqOn f g s) :
    CvJet k u y g x :=
  h.jeq_limit (.of_eqOn h.reg hg hx e)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
