module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.GradeTurnEquations

/-! # Spin covariance of reduced AP evolution -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {l l' : Pt → ℝ} {s s' : Pt → State} {p : Pt} {d : ℂ}

namespace TurnAt
variable (h : TurnAt d l l' s s' p)
include h

private lemma diff : DifferentiableAt ℝ s' (p.turn d) := by
  let g := h.change 0
  have ds : DifferentiableAt ℝ s (g.T (p.turn d)) := g.center.symm ▸ h.ds
  have dt : DifferentiableAt ℝ g.T (p.turn d) := (Pt.turnL d⁻¹).differentiableAt
  exact ((State.turnL d).differentiableAt.comp _ (ds.comp _ dt)).congr_of_eventuallyEq g.state

public lemma apRes (e : ℝ) :
    apRes e l' s' (p.turn d) = (apRes e l s p).turn d := by
  apply State.ext_ψ
  · rw [State.turn_conn, apRes_conn, sub_radial (e := e) h.diff, apRes_conn]
    simp only [h.F, F_radial_a h.ds, F_radial_b h.ds, F_radial_c h.ds,
      F_radial_t h.ds, F_radial_q h.ds]
    rfl
  · intro j hj
    rw [State.turn_ψ, apRes_ψ h.diff hj, apRes_ψ h.ds hj, mul_add]
    congr 1
    · split_ifs
      · exact h.A e j
      · rw [mul_zero]
    · split_ifs
      · rw [h.B, show ((j - 1 : ℕ) : ℤ) - 1 = (j : ℤ) - 2 by omega]
      · rw [mul_zero]

public lemma reduced {e : ℝ} (hr : ReducedAt e l s p) :
    ReducedAt e l' s' (p.turn d) := by
  constructor
  · rw [h.state.self_of_nhds, h.lapse.self_of_nhds, State.turn_good h.ne]
    exact hr.good
  · rw [h.apRes, hr.res]
    exact map_zero (State.turnL d)

end TurnAt

public lemma apLaw_descends (e : ℝ) (hi : IsInv l) :
    apLaw.Descends State.turnL (apParam e l) where
  inv p hp d hd := by rw [apParam, apParam, hi p hp d hd]; rfl
  cov s p d he hp hd h := by
    obtain ⟨ca, cs, _⟩ := h p (by simp)
    exact (TurnAt.of_equiv hd hp (cs.differentiableAt one_ne_zero)
      (ca.snd.snd.differentiableAt one_ne_zero) he hi).apRes e

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
