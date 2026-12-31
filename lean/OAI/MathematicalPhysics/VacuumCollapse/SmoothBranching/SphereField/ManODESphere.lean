module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs

/-!
# Spherical flow (definitions)

The angle on an ancient null generator solves an ODE tangent to the
sphere. We work with an ambient vector field and ambient flow maps
(unconstrained off the sphere).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

variable {n : ℕ}

/-- Angular vector field hypothesis; regularity is ambient. -/
structure Good (v : ℝ × V n → V n) (k : ℕ∞ω) (I : Set ℝ) : Prop where
  cd {t : ℝ} {x : V n} : t ∈ I → rad x = 1 → ContDiffAt ℝ k v (t, x)
  tangent {t : ℝ} {x : V n} : t ∈ I → rad x = 1 → x ⬝ᵥ v (t, x) = 0
  one_le : 1 ≤ k
  le_infty : k ≤ ∞
  interval : IsPreconnected I
  zero_mem : 0 ∈ I

/-- Angular trajectory from time zero. -/
def φ (v : ℝ × V n → V n) (p : ℝ × V n) : V n :=
  (odeC v).flow 0 p.2 p.1

/-- Backward label at time zero. -/
def label (v : ℝ × V n → V n) (p : ℝ × V n) : V n :=
  (odeC v).flow p.1 p.2 0

variable {v : ℝ × V n → V n} {I : Set ℝ} {k : ℕ∞ω}

lemma Good.mono (h : Good v k I) {l : ℕ∞ω} (hl : 1 ≤ l) (hlk : l ≤ k) :
    Good v l I where
  cd ht hx := (h.cd ht hx).of_le hlk
  tangent := h.tangent
  one_le := hl
  le_infty := hlk.trans h.le_infty
  interval := h.interval
  zero_mem := h.zero_mem

lemma Good.one (h : Good v k I) : Good v 1 I :=
  h.mono le_rfl h.one_le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField
