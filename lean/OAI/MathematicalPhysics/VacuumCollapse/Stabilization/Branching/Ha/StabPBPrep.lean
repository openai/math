module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBFoothold
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.HaCure
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTime
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Preparing the periodic station (Ha3)

At a heart site with chamber metrics as indicated, produce settings
(the two setups and the slot input) realizing the field equations at this
station. This includes stability of the auxiliary equations, and the
expansion stability condition, with supports as needed. We formulate
this without a repetition because of the local witnesses in the geometry.
We also obtain the prepared E setting at the intermediate step with
auxiliary channels but no allocator channels.

`k` here is an ordinary finite regularity request; there will be some
reserve above it in the input profiles.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Cal SmoothBranching.Geometry Branching.EAlg SmoothBranching.EAlg

class PrepAPI [SiteCore] : Prop where
  prepare {φ : Farm} {r : ℝ} {s : Shell} (rails : Finset (V 3))
      {u v : Ground (Ten ℝ)}
      (k : ℕ) (hk : 10000000 ≤ k)
      (h : Heart φ r s) (hl : 1 ≤ s.P)
      (hr : ∀ x ∈ rails, rad x < φ.rho)
      (hu : Profile (k + 10000) u)
      (hv : Profile (k + 10000) v)
      (pu : Function.Periodic u s.P)
      (pv : Function.Periodic v s.P)
      (ma : Mantle r s.g u v)
      (vac : VacPair r u v) :
    (∃ i e ξ, Fort φ.θ i e ξ r u v k s.P ∧
      (∀ z ∈ i.locus, s.sheet.gap z < 0 ∧ sp z ∉ rails) ∧
      (∀ z ∈ e.locus, s.rev.sheet.gap (Cyl.revT z) < 0)) ∧
    Foothold φ.θ r v k s.P {z | s.rev.sheet.gap (Cyl.revT z) < 0}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
