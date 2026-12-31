module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews

/-!
# Local uniqueness of news collars

Interface for globalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter News
open scoped Topology

class UAPI : Prop where
  /-- The news determines the germ of the marked solution along the
  entire past cone. -/
  identifies : ∀ {f : News} {X Y : Collar},
    X.Valid f → Y.Valid f → ∃ S φ a, X.Identifies Y S φ a
  /-- Uniqueness in the physical side; we state only germ uniqueness
  at the tip as needed for globalization. -/
  unique : ∀ {f : News} {X Y : Collar}, X.Valid f → Y.Valid f →
    ∀ {S φ a S' φ' a'}, X.Identifies Y S φ a → X.Identifies Y S' φ' a' →
      φ =ᶠ[𝓝[X.body] 0] φ'
  early : ∀ {f : News} {X : Collar},
    X.Valid f → CompactTime f → X.EarlyMinkowski

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
