module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCK

-- internal

/-!
# A re-extension in lab coordinates

The extension can be used as soon as the domain provides cones (no
cuts needed). It preserves high jets available at arbitrarily small
scales off the ray. No quantitative output needed off-domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false
public section
noncomputable section

open Set
variable {c : Source.Config} (p : Play c)

private def radius := Classical.epsilon fun r => CKCones p.domain univ r r

/-- Extension by CK cones of the lab metric from its physical domain. -/
def polish (p : Play c) : ER.TenF := /-impl-/
  ckExtend p.domain univ (radius p) (radius p) p.g

theorem polish_spec
    (cone : ∃ r, CKCones p.domain univ r r)
    (echo : ∀ x, x + X.cons p.L 0 ∈ p.domain ↔ x ∈ p.domain)
    (per : Cyl.Periodic p.g p.L)
    (ct : ContinuousOn p.g p.domain) :
    EqOn p.polish p.g p.domain ∧ Cyl.Periodic p.polish p.L ∧
    ∀ x k, CKAt k p.g p.domain x → CAt k p.polish x := /-impl-/ by
  have c : CKCones p.domain univ (radius p) (radius p) := Classical.epsilon_spec cone
  refine ⟨(c.ckExtend_eqOn p.g).mono subset_closure, ?_, fun x k h => ?_⟩
  · intro x
    unfold polish
    rw [c.ckExtend_period echo, show (fun y => p.g (y + X.cons p.L 0)) = p.g from funext per]
  · exact c.ckExtend_cAt (fun _ => h) (ct.mono (fun _ hy => interior_subset hy.1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
