module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveDifference
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveBoxProtection

/-! # Uniqueness on a box -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Law.Sound

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {S : Law P E} {a : Pt → P} {u v : Pt → E} {B : Box} {d : ℝ}

/-- Uniqueness for two fields solving with the same residual and
agreeing on the two incoming faces. Other faces are outflow.
It suffices to check the timely and outflow conditions on one field. -/
public lemma unique_box (h : S.Sound) (hB : B.Tidy)
    (ca : ∀ p ∈ B.set, ContDiffAt ℝ 1 a p)
    (cu : ∀ p ∈ B.set, ContDiffAt ℝ 1 u p)
    (cv : ∀ p ∈ B.set, ContDiffAt ℝ 1 v p)
    (hu : ∀ p ∈ B.set, S.Timely d (a p, u p))
    (hv : ∀ p ∈ B.set, (a p, v p) ∈ S.dom)
    (eqn : ∀ p ∈ interior B.set, S.resid a u p = S.resid a v p)
    (hi : ∀ p ∈ B.set, p.v = B.hi → ∀ e, 0 ≤ S.H (S.A 0 (a p, u p) e) e)
    (top : ∀ p ∈ B.set, p.w = B.top p.v →
      ∀ e, 0 ≤ S.H (S.graph (deriv B.top p.v) (a p, u p) e) e)
    (axis : EqOn u v B.axis) (base : EqOn u v B.base) :
    EqOn u v B.set := by
  have scene : S.Scene B.set a u :=
    ⟨ca, cu, fun p hp => (hu p hp).1, fun _ _ _ => ⟨d, fun p hp => hu p hp.1⟩⟩
  refine scene.unique h hB.ringCompact one_ne_zero cv hv eqn (fun p hp => ?_)
  refine or_iff_not_imp_left.mpr fun ne => ?_
  refine hB.outflow hp (mt (@axis p) ne) (mt (@base p) ne) ?_ ?_
  · intro eq φ hφ
    rw [one_mul, hφ.symbol, one_smul, zero_smul, add_zero]
    exact hi p hp eq _
  · intro eq φ hφ
    rw [one_mul, hφ.symbol_graph]
    exact top p hp eq _

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Law.Sound
