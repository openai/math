module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteFoyerClean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Station admission criterion

To pass the station test we can use the criteria for the solver plus
the base geometry in both chambers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

public section

open Cyl PRS.Cone Render

theorem Rect.tempered_of_base {g : Fabric} (h : ∀ b, Base (PRS.face b g)) (x) :
    Rect.Tempered g x := by
  intro b u _ hu
  have hu' : rad (sp u) ≤ 0.14 := hu.trans (by norm_num)
  refine ⟨(h b).tau u hu', fun hl => ?_⟩
  have hn := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl)
  rw [(h b).ori_i hu', ← rising_rad hn]
  exact (h b).rad_i ⟨hl, hu'⟩

theorem Clean.of_station [Station.API] [EAlg.GeometryAPI] {m p : ℕ} {g : Fabric}
    (hm : coreLevel ≤ m) (hg : VacGood m m p g)
    (hbase : ∀ b, Base (PRS.face b g)) : Clean m p g where
  pos := hg.pos
  echo := hg.echo
  good _ := hg.of_dvd hm hm
  sound := {
    cd := fun _ => hg.cd.contDiffAt
    sliced := hg.good
    vac := fun _ hx => by
      have h₂ : 2 ≤ m := le_trans (by rw [coreLevel_eq, baseLevel_eq]; omega) hm
      exact (grav_eq_zero_iff hx (det_ne_of_good hg.good hx)
        ((hg.cd.contDiffAt hx).of_le (by exact_mod_cast h₂))).mp (congrFun hg.vac _)
    tempered := fun x _ => Rect.tempered_of_base hbase x
  }

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
