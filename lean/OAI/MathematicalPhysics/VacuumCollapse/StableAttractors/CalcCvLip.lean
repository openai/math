module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import Mathlib.Analysis.Calculus.ContDiff.RCLike

-- internal

/-!
# Local Lipschitz cost at a common limit
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x y : ℋ E} {a : E}

theorem dom_post_cv (hf : ContDiffAt ℝ 1 f a) (hx : Cv x a) (hy : Cv y a) :
    ordinary.Dom (f x - f y) ‖x - y‖ := /-impl-/ by
  obtain ⟨C, s, hs, hl⟩ := hf.exists_lipschitzOnWith
  refine ⟨C, ?_⟩
  evt [hx hs, hy hs] with i j
  rw [abs_norm]
  exact hl.norm_sub_le i j

theorem Gauge.Dom.post_cv {G : Gauge} {r : ℋ ℝ} (h : G.Dom (x - y) r)
    (hf : ContDiffAt ℝ 1 f a) (hx : Cv x a) (hy : Cv y a) :
    G.Dom (f x - f y) r := /-impl-/
  (of_ordinary (dom_post_cv hf hx hy)).trans h.norm

theorem Scale.Bd.post_cv {K : Scale} {b : ℝ} (h : K.Bd b (x - y))
    (hf : ContDiffAt ℝ 1 f a) (hx : Cv x a) (hy : Cv y a) :
    K.Bd b (f x - f y) := /-impl-/
  of_dom (h.dom.post_cv hf hx hy)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
