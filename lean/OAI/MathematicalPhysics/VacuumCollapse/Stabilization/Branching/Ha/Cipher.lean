module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.IVPairSwitch
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
Compatibility of the local settings in a pair of chambers. We require
this on the entire overlap with a slight margin.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open scoped ENat

def Compatible (i e : Setup) : Prop :=
  ∃ ε > (0 : ℝ), ∀ z : V 4, radF (sp z) ∈ Set.Icc (0.123 - ε) (0.133 + ε) →
    e.localS.uncurry z = EAlg.pullS (jacmat World.switchF z)
      (WJ.hess World.switchF z) (i.localS.uncurry (World.switchF z))

structure Cipher (i e : Setup) (k : ℕ∞) (P : ℝ) : Prop where
  west : i.RightI k P
  east : e.RightE k P
  span : i.span = e.span
  compatible : Compatible i e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
