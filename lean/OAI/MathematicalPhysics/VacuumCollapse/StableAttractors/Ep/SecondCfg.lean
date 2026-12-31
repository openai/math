module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.Config
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondRoot

/-!
# Station configuration in the parameter hierarchy
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Common configuration for constructing the stock. -/
def cfg [Epoch] : Source.Config where
  M := preM
  N := Epoch.num alpha_stage
  count := nStar
  r := root
  D := srcDepth

theorem cfg_alpha [Epoch] : cfg.α = α := rfl

theorem early_cfg : Early 30000001 cfg :=
  (Early.const 30000001 Source.Config.mk)
    |>.ap (Early.num (show preM_stage < _ by decide))
    |>.ap (Early.num (show alpha_stage < _ by decide))
    |>.ap (Early.num (show 1500000 < _ by decide))
    |>.ap early_root
    |>.ap early_srcDepth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
