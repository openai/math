module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondConicBase

/-!
# Base phase equations used in `Lens.Spec`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

/-- Base geometric-optics conditions at a point: optical phase,
transport, Lorenz condition and circular polarization. -/
structure BeamEq (s : Frozen) (base : TenF) (φ : ScalF)
    (A : CTenF) (x : Pt) : Prop where
  optical : Raw.quad (invTen (base x)) (grad4 φ x) = 0
  transport : s.cfront base φ A x = 0
  lorenz : Raw.symC (R := ℂ) (fun i => invTen (base x) i)
    (fun i => Complex.ofReal (grad4 φ x i)) (A x) = 0
  circular : Raw.deWitt (R := ℂ) (fun i => invTen (base x) i) (A x) (A x) = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
