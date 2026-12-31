module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Lilt
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.LaserBand
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserPlan
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Register for the exterior expansion

Fix the board used throughout a laser campaign.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

class Mount where
  lamp : Cal.Env → (V 4 → ℝ)
  chip : Cal.Env → Set (V 4)

def board [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount]
    (e : Cal.Env) : Board e.θ :=
  ⟨(Port.Control.Base.show0 e).toTake, Port.Control.Base.count e, Ray.Layout.fleet e,
    pulse, Plan.mold e, Album.Base.venue e, Mount.lamp e, Mount.chip e, e.n⟩

namespace Board

open Filter Topology SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next

variable {θ : Turf} (B : Board θ)

/-- Basic clearance conditions on the geometry for the exterior expansion. -/
structure Porch : Prop extends B.Basic where
  lamp_box {x : Sp} : B.tag.coord x ∈ B.M.box B.tag → B.lamp =ᶠ[𝓝 x] fun _ => 1
  chip_cut {x} : x ∈ B.chip → ‖B.tag.coord x‖ < B.τ.cut
  chip_off : Disjoint B.chip B.τ.scene.setup.locus
  locus : B.τ.scene.setup.locus ⊆ B.flat
  low {z} : z ∈ B.S.lower → B.X z ∉ B.fleet.lanes
  high {z} : z ∈ B.top → B.X z ∉ B.fleet.lanes

def Bright (f : Scalar) : Prop :=
  (∀ x : Hy Sp, Ev (x ∈ B.flat) → AllJetAt .base 1 f x) ∧
  (∀ z : Hy Sp, Ev (z ∈ B.S.band) → AllJetAt .base 1 (f ∘ B.cam z) 0)

/-- Estimates on the jacket used at the exterior lanes. -/
structure Silver (j : Beam) : Prop where
  phase : B.Bright j.φ
  mask : B.Bright j.ρ
  visible (x : Hy Sp) : Ev (x ∈ B.flat ∩ B.rays 10) → 1 ≲ ‖grad j.φ x‖
  long (z : Hy Sp) : Ev (z ∈ B.S.band) → Ev (B.X z ∈ B.rays 10) →
    ‖sp z‖ ≺ 1 → 1 ≲ B.S.ρ (sp z) * pd 1 (j.φ ∘ B.X) z

end Board

class Mount.API [Requested] [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount] :
    Prop where
  porch {e} (he : Requested.valid e) : (board e).Porch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
