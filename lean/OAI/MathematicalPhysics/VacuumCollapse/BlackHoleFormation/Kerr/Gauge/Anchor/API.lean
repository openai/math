module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.LinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Anchor for the exterior gauge: interface

One point on the sphere `x=1/4`. From the spatial jet of a connection
perturbation there, recover the mass/spin shift of a Kerr perturbation.
Also recover the pure-gauge primitive at this point, modulo global Killing
fields. These recoveries will only be needed on actual Kerr + pure-gauge
modes, but we want a *linear measurement defined on all inputs*.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open SmoothBranching
open SmoothBranching.CEFE

/-- The anchor point. -/
def y0 : V 3 := (7/4 : ℝ) • Pi.single 2 1

lemma x_y0 (t : ℝ) : x (tx t y0) = 1/4 := by
  rw [x_tx, y0, rad_smul, rad]
  norm_num

/-- Stationary infinitesimal symmetry. -/
structure Killing (k : V 4 → TAlg) : Prop where
  stationary {v w : V 4} : sp v = sp w → k v = k w
  cd {v : V 4} : 0 < x v → x v ∈ Model.band → ContDiffAt ℝ ∞ k v
  stab {v : V 4} : 0 < x v → x v ∈ Model.band → (k v).act (Model.I v) = 0
  par {v : V 4} : 0 < x v → x v ∈ Model.band → ∀ i, connPd Model.K i k v = 0

/-- Kerr plus pure gauge near the anchor. -/
structure Mode (α : V 3 → Fin 3 → TAlg) (p : V 4) (z : V 3 → TAlg) : Prop where
  cd : ContDiffAt ℝ 2 α y0
  cd_z : ContDiffAt ℝ 2 z y0
  stab : ∀ᶠ y in 𝓝 y0, (z y).act (Model.I (tx 0 y)) = 0
  eqn : ∀ᶠ y in 𝓝 y0, ∀ i, α y i =
    pd i z y + Model.K (tx 0 y) i.succ (z y) + Model.derA (tx 0 y) p i.succ

class API where
  read : (V 3 → Fin 3 → TAlg) →ₗ[ℝ] V 4 × TAlg
  bound : ∃ C : ℝ, ∀ α, ContDiffAt ℝ 2 α y0 → ‖read α‖ ≤ C * jnorm 2 α y0
  congr {α β} : α =ᶠ[𝓝 y0] β → read α = read β
  recover {α p z} : Mode α p z →
    ∃ k, Killing k ∧ read α = (p, z y0 - k (tx 0 y0))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor
