module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysTapeGeometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Install -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeOpenSkyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutSharp

-- internal

/-!
# Installing tape results
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Ribbon Kit

theorem realForce : Usually RealForce := /-impl-/ by
  refine (Fill.installed.and (crossings₀.and (calibration₀.and sharp_seed))).mono ?_
  rintro _ ⟨i, cr, ca, s⟩ R l ok
  have rig := (i R).rig l ok
  have builds : R.reed.Builds l (R.path l) (fun _ => uSeedOn tuned l) := by
    refine ⟨ok, ?_, rig.loaded⟩
    cases R
    · exact Or.inl ⟨rfl, rig.inner rfl⟩
    all_goals exact Or.inr ⟨rfl, rig.outer (by decide)⟩
  specialize s l ok
  refine ⟨rig, ok, cr builds s, s, ca.built builds, ?_⟩
  have v : (R.test l).Valid := rig.product.test
  refine rig.strong.force v rig.product.geometry.toGeo ?_ ?_
  · intro x hx
    exact .of_ordinary (rig.product.bounds hx).2.2.2
  · change (R.test l).Dispersed (R.tapes l)
      ((R.tapes l).chief (R.path l).c.s (uIncOn tuned l))
    simp only [Region.path_case]
    exact rig.dispersed

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
