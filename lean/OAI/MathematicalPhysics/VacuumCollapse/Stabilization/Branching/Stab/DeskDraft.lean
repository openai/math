module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Tangent
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPolicyLicense
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.EastDevice
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Physical tangent criterion for rendering

We ask for joint control of
* On the shrinking side, shrinking-chamber **rates** in addition
  to circuit marks. This prepares the analytic stationary problem
  with rates fixed.
* On the expanding side, the extra meters.

These rates on the shrinking side are no longer among the rank demands
*after* stabilization.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab

open Set Cal SmoothBranching.Cyl Stabilization

/-- Joint rank criterion on a physical vacuum solution; here the two sets
of marks are independently keyed. -/
structure Draft (e : Env) (s : Site)
    (kit : Hb.MarkKit) (z : Hb.Knob → ℝ)
    (d : EastDevice) (k : Hb.Knob → ℝ) : Prop where
  cd : IsCd (92 * e.θ.S / 100 : ℕ) s.g
  works : kit.Works (e.job s.P) e.θ.S
  mounted : kit.Mounted (e.job s.P) {y | rad (sp y) < 0.130} s.i z s.program
  supports : e.policy.Supports s
  mount : ∀ k', EqOn k k' ↑d.keys → e.policy.Mount s d k'
  gauge : d.Gauge (75 * e.θ.S / 100) s.P s.e k
  reach : ∀ (y : Pass.Y (e.job s.P)) (b : ℕ → ℝ), ∃ h dz dk,
    Render.CapTangent 2 s.p (92 * e.θ.S / 100) s.g h ∧
    Pass.Allowed (e.job s.P) dz ∧
    Pass.diff (e.job s.P) kit s.i z (gi h) dz = y ∧
    EqOn (d.dval s.e k (geP h) dk) b ↑d.rows

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
