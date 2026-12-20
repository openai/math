module

public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open scoped Quaternion

variable {ι : Type*}

def colProbe : (Fin 2 → ℝ) →ₗ[ℝ] (ι → ℍ) →ₗ[ℝ] QCol (ι × Fin 2) where
  toFun x :=
    { toFun := fun z => QCol.ofFun fun i => x i.2 • z i.1
      map_add' := by
        intros
        ext i j : 1
        simp [smul_add]
      map_smul' := by
        intro r z
        ext i j : 1
        simp [smul_comm _ r] }
  map_add' := by
    intros
    ext z i j : 2
    simp [add_smul]
  map_smul' := by
    intros
    ext z i j : 2
    simp [mul_smul]

@[simp] lemma colProbe_apply (x : Fin 2 → ℝ) (z : ι → ℍ) (i j) :
    colProbe x z i j = x i.2 • z i.1 :=
  rfl

@[fun_prop] lemma continuous_colProbe {X : Type*} [TopologicalSpace X]
    {x : X → Fin 2 → ℝ} {z : X → ι → ℍ} (hx : Continuous x) (hz : Continuous z) :
    Continuous fun p => colProbe (x p) (z p) := by
  refine continuous_matrix fun i j => ?_
  simp_rw [colProbe_apply]
  fun_prop

end OAI.NumberTheory.BSD.C11
