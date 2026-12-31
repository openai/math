module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF

/-!
# Clean branch conditions, Eulerian

Port between CleanKit and FilmKit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open Set

@[expose] public section
noncomputable section

open ER Fifth
variable [Epoch]

/-- Residual and closedness bounds on a working cylinder. -/
structure EulerClean (a m : ℝ) (l : ℋ LF) : Prop where
  closed (x : ℋ (X 4)) : Ev (x ∈ work a) →
    Ev (∀ i j, pd i (Raw.z ∘ (frozen l).a) x j = pd j (Raw.z ∘ (frozen l).a) x i)
  constraint : (workV a).Bd m ((frozen l).C (metric l))
  residual : (workV a).Bd m ((frozen l).F (metric l))
  stress : (workV a).Bd m (frozen l).f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
