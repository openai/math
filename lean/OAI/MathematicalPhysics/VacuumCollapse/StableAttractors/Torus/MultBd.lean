module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic

/-!
# MultBd
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ}

/-- Symbol bounds for a Fourier multiplier, including just one discrete
difference. Thus sufficient for gain one in scalar commutators. -/
structure MultBd (q : ℝ) (m : D d) (M : ℝ) : Prop where
  bound (k : Z d) : ‖m k‖ ≤ M * wt k ^ q
  diff (k l : Z d) : wt (k - l) ≤ wt l / 2 →
    ‖m k - m l‖ ≤ M * wt (k - l) * wt l ^ (q - 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
