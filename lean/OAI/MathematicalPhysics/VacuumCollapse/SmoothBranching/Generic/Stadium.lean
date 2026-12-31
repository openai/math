module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Wardrobe

/-!
# Realization of arena goodness
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stab Cal

variable [Costumer] [Cusp.Engine] [Tracks] [Gear.Climate]

def Bright {θ : Turf} (τ : Take θ) (R : ℝ) (G : Gallery) : Prop :=
  ∀ z q q', (z, q) ∈ closure G → dir q' = dir q → Spot τ R z q'

structure Eligible (u : Arena) : Prop where
  pos : 0 < u.R
  dress : Attired u.env u.a u.s u.R u.U u.V
  grand {p} : u.Has p → Grand u.env true (u.star p).site u.gallery
  bright {p} : u.Has p → Bright (u.star p).toTake u.R u.gallery

@[instance_reducible] def stadium : Stadium := ⟨Eligible⟩

attribute [local instance] stadium
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.stadium

theorem wardrobe : Wardrobe := ⟨fun h => Eligible.dress h⟩

variable [Stage] [PrimedAPI] [SiteCore] [SiteData] [StoryAPI]

theorem entrance : Entrance where
  basic h := (Eligible.dress h).chart.toBasic
  pos h := Eligible.pos h
  story h hp := ((Eligible.dress h).primed hp).rendered.bare.story
  k h hp := ((Eligible.dress h).primed hp).rendered.bare.k
  site h hp := ((Eligible.dress h).primed hp).rendered.bare.good
  keyed h hp := ((Eligible.dress h).primed hp).keyed
  grand h hp := Eligible.grand h hp
  labelDir h hp := Eligible.bright h hp _ _ _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.wardrobe SmoothBranching.Generic.entrance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
