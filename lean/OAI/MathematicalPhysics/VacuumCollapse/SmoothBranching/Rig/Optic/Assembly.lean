module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic.Strong.Legs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic.Weak.Kick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic.Distance

/-!
# Optical estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic

set_option autoImplicit false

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

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Optic.solve

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Optic
