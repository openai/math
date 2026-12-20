module

public import OAI.NumberTheory.BSD.C11.QReal

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open scoped Quaternion

/-- Repeat a real plane probe at every row. -/
def broadcast (J : Type*) : (Fin 2 → ℝ) →ₗ[ℝ] QCol (J × Fin 2) :=
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (J × Fin 2 → ℝ) :=
    { toFun x i := x i.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  QCol.ofReal.comp f

@[simp] lemma broadcast_apply (J : Type*) (x : Fin 2 → ℝ) (i) (j) :
    broadcast J x i j = (x i.2 : ℍ) := rfl

end OAI.NumberTheory.BSD.C11.G
