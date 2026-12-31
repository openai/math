module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic

/-!
# Fiber coordinates

Geometric equations use small vector spaces, e.g. 2-forms valued in the
Lorentz algebra. `Axis` fixes a coordinate order in each space, flattening
these nested products into one finite index set for the analytic engine.
Rotations of orthonormal frames act orthogonally on these coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

class Axis (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Idx : Type
  [fin : Fintype Idx]
  coords : E ≃L[ℝ] (Idx → ℝ)

export Axis (Idx coords)
attribute [instance_reducible] Axis.fin
attribute [instance] Axis.fin

namespace Axis
open SmoothBranching

instance : Axis ℝ where
  Idx := Unit
  coords := {
    toFun := fun x _ => x
    invFun := fun v => v ()
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    continuous_toFun := continuous_pi fun _ => continuous_id
    continuous_invFun := continuous_apply _
  }

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Axis F]

instance : Axis (E × F) where
  Idx := Idx E ⊕ Idx F
  coords := (coords.prodCongr coords).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ)).symm

instance {ι : Type} [Fintype ι] : Axis (ι → E) where
  Idx := ι × Idx E
  coords := (ContinuousLinearEquiv.piCongrRight fun _ => coords).trans {
    toFun := fun x j => x j.1 j.2
    invFun := fun v i j => v (i,j)
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    continuous_toFun := continuous_pi fun j => (continuous_apply j.2).comp (continuous_apply j.1)
    continuous_invFun := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _
  }

instance : Axis CEFE.LorAlg := inferInstanceAs (Axis (V 3 × V 3))

def ip (x y : E) : ℝ := coords x ⬝ᵥ coords y

lemma ip_prod (x y : E × F) : ip x y = ip x.1 y.1 + ip x.2 y.2 :=
  Fintype.sum_sum_type _

lemma ip_pi {ι : Type} [Fintype ι] (x y : ι → E) :
    ip x y = ∑ i, ip (x i) (y i) :=
  Fintype.sum_prod_type _

end Axis

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
