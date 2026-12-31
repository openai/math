module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Base
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Height

/-!
# Auxiliary null graph near the horizon

We specify estimates for VI §OH, for exterior metrics on the cylinder
settling as in `Kerr.Spec`. We ask for a null graph with the right delay
rate and integrable errors. Its identification with an event boundary
in the actual spacetime will be a separate matter.

The jet estimate freezes Kerr parameters at the evaluation time. Thus
it controls even time derivatives comparing to that *constant* reference.
Height functions are extended to ambient angle space with the same bound.

To simplify combining applications, we pick the height uniformly in
the metric by classical choice (not depending on witnesses or constants).
`Backdrop.h` uses this choice and `Backdrop.eventually_horizon` is the
package of estimates. See `Kerr.Horizon.spec` for Lipschitz comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace Kerr
open SmoothBranching

open Set
open scoped Matrix

namespace Height

/-- Working neighborhood, chosen to include even the inner wall. -/
def tube : Set (V 4) :=
  {z | -0.01 < z 0 ∧ x z ∈ Icc 0.499999 0.5000005}

/-- Error in the angular motion on the graph from instantaneous Kerr rotation. -/
def wobble (h : Height) (g : V 4 → Mat 4 4) (m : Motion) (t : ℝ) (n : V 3) :=
  h.turn g (h.pt t n) - Model.omega (m.path t) ⨯₃ n

/-- Estimates on the graph, null generator field and its extension off the graph.
`gap_rate` controls the maximum gap-widening speed; `redshift` controls affine
parameterization. -/
structure Good (h : Height) (g : V 4 → Mat 4 4) (m : Motion) (C : ℝ) : Prop where
  cd {u : ℝ × V 3} (hu : -0.01 < u.1) : ContDiffAt ℝ 30 h u
  range {u : ℝ × V 3} (hu : -0.01 < u.1) : h u ∈ Ioo 0.4999999 0.5000001
  jet {u : ℝ × V 3} (hu : -0.01 < u.1) :
    jnorm 30 (fun y => h y - Model.xPlus (m.path u.1)) u ≤ C * m.env u.1

  light_cd {z} (hz : z ∈ tube) : ContDiffAt ℝ 1 (h.light g) z
  light_time {z} (hz : z ∈ tube) : h.light g z 0 = 1
  light_null {z} (hz : z ∈ tube) : bil (g z) (h.light g z) (h.light g z) = 0
  gap_rate {z} (hz : z ∈ tube) :
    |fderiv ℝ h.gap z (h.light g z) - Model.kappa (m.path (z 0)) * h.gap z| ≤
      C * (|h.gap z| + m.env (z 0)) * |h.gap z|
  turn_gap {z} (hz : z ∈ tube) :
    ‖h.turn g z - h.turn g (h.pt (z 0) (ang z))‖ ≤ C * |h.gap z|
  wobble_le {t n} (ht : -0.01 < t) (hn : rad n = 1) :
    ‖h.wobble g m t n‖ ≤ C * m.env t
  wobble_lip {t n n'} (ht : -0.01 < t) (hn : rad n = 1) (hn' : rad n' = 1) :
    ‖h.wobble g m t n - h.wobble g m t n'‖ ≤ C * m.env t * ‖n - n'‖

  cov_null {z : V 4} (hz : -0.01 < z 0) (he : h.gap z = 0) :
    bil (g z)⁻¹ (h.cov z) (h.cov z) = 0
  cov_mono {z : V 4} (hz : -0.01 < z 0) (he : h.gap z = 0) :
    (Cone.ofSlice (g z)).mono (h.cov z)
  redshift {z v : V 4} (hz : -0.01 < z 0) (he : h.gap z = 0)
    (hv : v 0 = 1) (hc : bil (g z) v v ≤ 0) (ht : fderiv ℝ h.gap z v = 0) :
    0.1 ≤ Coord.christApply (physical g) z v v 0

end Height

namespace Horizon

/-- Uniform constants, including for comparisons at fixed times. -/
structure Bounds (H : (V 4 → Mat 4 4) → Height) (δ C : ℝ) : Prop where
  good {d : Backdrop} (hd : d.Valid 40 δ) : (H d.g).Good d.g d.m C
  lip {d d' : Backdrop} {η : ℝ} (hd : d.Valid 40 δ) (hd' : d'.Valid 40 δ)
    (hc : OutClose 40 d.g d'.g η)
    {u : ℝ × V 3} (hu : -0.01 < u.1) :
    jnorm 30 (H d.g - H d'.g) u ≤ C * η

/-- Chosen height assignment satisfying all bounds jointly. -/
def height : (V 4 → Mat 4 4) → Height :=
  Classical.epsilon fun H => ∃ δ > 0, ∃ C > 0, Bounds H δ C

end Horizon

class HorizonAPI : Prop where
  solve : ∃ H, ∃ δ > 0, ∃ C > 0, Horizon.Bounds H δ C

namespace Horizon

theorem spec [HorizonAPI] : ∃ δ > 0, ∃ C > 0, Bounds height δ C :=
  Classical.epsilon_spec HorizonAPI.solve

end Horizon
end Kerr

namespace Backdrop

open Kerr Filter

def h (d : Backdrop) : Height :=
  Horizon.height d.g

theorem eventually_horizon [HorizonAPI] :
    ∃ C > 0, ∀ᶠ d in general, d.h.Good d.g d.m C := by
  obtain ⟨δ, hδ, C, hC, h⟩ := Horizon.spec
  exact ⟨C, hC, (eventually_valid 40 hδ).mono fun _ hd => h.good hd⟩

end Backdrop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
