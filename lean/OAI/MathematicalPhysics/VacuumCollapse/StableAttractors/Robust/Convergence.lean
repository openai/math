module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Top
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Singular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Steps

-- internal

/-!
# Robust propagation on lifted systems

Lifting API, [V] L2. See `Top` for the lift and `Steps` for proofs
and an overview. We expose stability and the transfer of defect
transport *from* the top system (level one on spatial derivatives)
back down the chain to the original system.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open Wave Wave.HF Torus

variable {ι : Type} [Fintype ι] {K : Scale} {I : ℋ (Set ℝ)}
variable {a : ℋ (LinearEq ι)} {L : LinearEq ι}

theorem SingularTop.singular (h : SingularTop K I a L) :
    Singular K I a L := /-impl-/
  (Steps.strong h).toSingular

theorem weak_gradN {x : ℋ (State ι)} (d : ℕ) (hx : Weak (Y ι) (d + 1) x) :
    Weak (Y (Aux ι d)) 1 (gradN d x) := /-impl-/ by
  have g := Steps.weak_gradN hx d
  rwa [add_sub_cancel_left] at g

variable [DecidableEq ι]

theorem SingularTop.liftN_singular (h : SingularTop K I a L) (d : ℕ) :
    Singular K I (liftN d a) (liftN d L) := /-impl-/
  ((Steps.strong h).repeatUp d).toSingular

/-- Transfer defect transport along the derivative chain. In particular
this can be used if `gradN d y` is obtained, up to a strongly vanishing
error, by evolving `gradN d x` with the perturbed lifted system under
`SingularTop` (by `Singular.hf`). -/
theorem Reference.hf_of_gradN (h : Reference 102 L)
    (d : ℕ) {s t : ℝ} {x y : ℋ (State ι)}
    (hx : Weak (Y ι) (d + 1) x) (hy : Weak (Y ι) (d + 1) y)
    (hg : HF (liftN d L) 1 s t (gradN d x) (gradN d y)) :
    HF L (d + 1) s t x y := /-impl-/ by
  refine Steps.unwind (Steps.score h) hx hy d (by simp) ?_
  rwa [add_sub_cancel_left]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
