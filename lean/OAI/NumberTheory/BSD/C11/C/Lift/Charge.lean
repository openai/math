module

public import OAI.NumberTheory.BSD.C11.Tag
public import OAI.NumberTheory.BSD.C11.QReal
public import OAI.NumberTheory.BSD.C11.B.Biform

/-!
# Block matrix uncentering charge
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.Tag

variable (J : Type) [Fintype J] [DecidableEq J]

/-- Assemble raw real two-column shifts block diagonally. -/
def blocks : (J → Herm (Fin 2) ℝ) →L[ℝ] QHerm (J × Fin 2) :=
  LinearMap.toContinuousLinearMap <|
    (QHerm.blocksLinear (Equiv.refl (J × Fin 2))).comp ({
      toFun x j := QHerm.ofReal (x j)
      map_add' _ _ := funext fun _ => map_add QHerm.ofReal _ _
      map_smul' _ _ := funext fun _ => map_smul QHerm.ofReal _ _
    } : _ →ₗ[ℝ] (J → QHerm (Fin 2)))

/-- Combined charge; going from centered to raw adds this. -/
def charge : (J → Tag) →L[ℝ] QHerm (J × Fin 2) :=
  (blocks J).comp (LinearMap.toContinuousLinearMap {
    toFun x j := (x j).g
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  })

variable {J}

lemma charge_blocks (x : J → Tag) :
    charge J x = blocks J (fun j => (x j).g) := rfl

lemma blocks_apply (a) :
    blocks J a = QHerm.blocks (Equiv.refl _) (fun j => QHerm.ofReal (a j)) :=
  rfl

lemma eval_blocks (a : J → Herm (Fin 2) ℝ) (z : QCol (J × Fin 2)) :
    (blocks J a).eval z = ∑ j, (QHerm.ofReal (a j)).eval (z.submatrix (j, ·) id) :=
  QHerm.eval_blocks (Equiv.refl _) _ z

lemma eval_charge (x : J → Tag) (z : QCol (J × Fin 2)) :
    (charge J x).eval z = ∑ j, (QHerm.ofReal (x j).g).eval (z.submatrix (j, ·) id) :=
  eval_blocks _ _

end OAI.NumberTheory.BSD.C11.Tag
