module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Conormal

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Axis

set_option autoImplicit false

public section

theorem sum {E : Type*} [AddCommMonoid E] (f : Axis → E) :
    ∑ a, f a = f time + f radial + ∑ i, f (ang i) := by
  have e : (Finset.univ : Finset Axis) = insert time (insert radial (Finset.univ.image ang)) := by
    ext a
    cases a <;> simp
  rw [e, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ => ang.inj), add_assoc]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Axis
