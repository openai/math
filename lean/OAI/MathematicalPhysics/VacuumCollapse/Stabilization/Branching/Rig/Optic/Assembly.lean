module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Strong.Legs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Weak.Kick
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Distance
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic

/-!
# Optical estimates
-/

set_option autoImplicit false

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

public theorem solve [Geometry.Kernel.API] [CurvatureAPI] : Theory where
  power := by
    intro _ _ _ _ _ d n τ χ g h w G F p k H s i j B m l
    have x : Strong.Basis n ⟨d,τ,χ,g,h,w,G,F,k,H,p⟩ := ⟨s,i⟩
    exact x.full ⟨m,l⟩ j
  lens := by
    intro _ _ _ _ _ d h w G F p k H s i j B m l
    have x : Weak.Garden ⟨d,h,w,G,F,k,H,p⟩ := ⟨s,i⟩
    exact x.full ⟨m,l⟩ j
  carve := carve

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Optic.solve

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic
