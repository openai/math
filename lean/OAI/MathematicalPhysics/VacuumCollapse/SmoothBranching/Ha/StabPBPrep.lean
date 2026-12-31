module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.HaCure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs

/-!
# Preparing the periodic station (Ha3)

At a heart site with chamber metrics as indicated, produce settings
(the two setups and the slot input) realizing the field equations at this
station. This includes stability of the auxiliary equations, and the
expansion stability condition, with supports as needed. We formulate
this without a repetition because of the local witnesses in the geometry.

`k` here is an ordinary finite regularity request; there will be some
reserve above it in the input profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cal Geometry EAlg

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
    ∃ i e ξ, Fort φ.θ i e ξ r u v k s.P ∧
      (∀ z ∈ i.locus, s.sheet.gap z < 0 ∧ sp z ∉ rails) ∧
      (∀ z ∈ e.locus, 0 < (edge s.e World.rim World.stop).gap z) ∧
      (φ.crease = true → e.nx = 0 ∧ e.nc = 0 ∧ e.na = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
