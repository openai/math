module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch

/-!
Compatibility of the local settings in a pair of chambers. We require
this on the entire overlap with a slight margin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ENat

def Compatible (i e : Setup) : Prop :=
  ∃ ε > (0 : ℝ), ∀ z : V 4, rad (sp z) ∈ Set.Icc (0.123 - ε) (0.133 + ε) →
    e.localS.uncurry z = EAlg.pullS (jacmat World.switch z)
      (WJ.hess World.switch z) (i.localS.uncurry (World.switch z))

structure Cipher (i e : Setup) (k : ℕ∞) (P : ℝ) : Prop where
  west : i.RightI k P
  east : e.RightE k P
  span : i.span = e.span
  compatible : Compatible i e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
