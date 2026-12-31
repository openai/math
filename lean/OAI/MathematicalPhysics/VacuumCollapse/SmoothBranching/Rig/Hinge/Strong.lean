module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNHingeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Slot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# Certifying a strong hinge (Nh)

A sufficient condition for the hinge tests `Hinge`, from invariant
graphs with a large isotropic slope gap, and a center curve
demonstrating a strict parabolic coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Bichar Ultra Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

abbrev Endom := V 2 →L[ℝ] V 2

def graph (K : Endom) (x : V 2) : Hb.Phase := ((0,x), K x)

structure Splits (f : Hb.Phase → Hb.Phase) (K U G J : Endom)
    (c : ℝ → Hb.Phase) (h : ℝ → ℝ) : Prop where
  stable : ∀ x, fderiv ℝ f 0 (graph K x) = graph K (G x)
  unstable : ∀ x, fderiv ℝ f 0 (graph U (J x)) = graph U x
  reg : ContDiffAt ℝ 2 c 0
  scalar : ContDiffAt ℝ 2 h 0
  invariant : ∀ᶠ t in 𝓝 0, f (c t) = c (h t)
  origin : c 0 = 0
  zero : h 0 = 0
  linear : deriv h 0 = 1
  positive : 0 < (deriv c 0).1.1
  neg : deriv (deriv h) 0 < 0

class StrongAPI : Prop where
  bridge {Λ P Δ : Hy ℝ} {g : Hy Met} {e : Hy Phase} {v : Hy Vertex}
      {K U G J : Hy Endom} {c : Hy (ℝ → Hb.Phase)} {h : Hy (ℝ → ℝ)}
      (hΛ : Ev (0 ≤ Λ))
      (per : Ev (Function.Periodic g (tx P 0)))
      (unit : Ev (rad e.2 = 1))
      (reg : Ev (Through g {z | ContDiffAt ℝ 4 g z} 0 e P))
      (fix : Ev (ray g 0 e P = e))
      (inside : Ev (v.x 0 ∈ Ioo 0 P))
      (aligned : Ev (Aligned g (ray g 0 e (v.x 0)) v))
      (split : Ev (Splits (v.bounce P g) K U G J c h))
      (pos : Ev (0 < Δ))
      (small : Δ ≺ 1)
      (gap : ‖Δ • (U - K) - 1‖ ≺ 1)
      (hyper : ‖G‖ + ‖J‖ ≺ Δ * Real.exp (-3 * Λ * P))
      (strong : (deriv c 0).1.1 ≺ Δ * deriv (deriv h) 0)
      (tilt : ‖(deriv c 0).1.2‖ ≲ (deriv c 0).1.1) :
    Ev ((∃ b, Hb.AtBridge P g e b) ∧ Hinge Λ P g e v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Hinge
