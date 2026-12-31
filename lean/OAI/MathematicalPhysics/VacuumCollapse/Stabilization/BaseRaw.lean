module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Base
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open Stabilization

/-!
# Raw host

Starting point for the rig installation in IV: an unprogrammed,
hole-free site at high regularity (not yet restored orders).
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching
open Stabilization.Branching

open Stabilization.Branching.Cal SmoothBranching.Ultra

def RawHost [SiteCore] (φ : Farm) (n : ℕ) : Prop :=
  ∃ s : Shell, Dwells φ 0.202 s ∧ s.g = s.f ∧ Cyl.IsCd n s.g

class RawHostAPI [SiteCore] : Prop where
  raw : Ev (∃ φ : Farm, φ.θ = Param.turf ∧ RawHost φ (giant 500))

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
