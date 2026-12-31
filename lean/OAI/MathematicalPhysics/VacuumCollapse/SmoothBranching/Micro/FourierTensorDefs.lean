module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierArray

/-!
# Tensor products of array operators

We model tensors by arrays on product index types. No symmetry convention.
The usual Hilbert tensor product is represented by the subspace of square-summable
arrays. For the algebra we stay in ambient array spaces, and exhibit operations
`onFst`, `onSnd`, `crossOp` on **total** operators, given by explicit functorial formulas.

For `T : Op I J`, we take the array of its matrix entries in row-major order
(`vecOp T`), so composing on the left is acting `onFst`. There is no complex
conjugation in these formulas (`transp` for transpose).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {I J K L : Type}

/-- Outer product, without conjugation. -/
def outer : Arr I →ₗ[ℂ] Arr J →ₗ[ℂ] Arr (I × J) :=
  LinearMap.mk₂ ℂ (fun u v p => u p.1 * v p.2)
    (fun u v w => funext fun (i,j) => add_mul (u i) (v i) (w j))
    (fun c u v => funext fun (i,j) => mul_assoc c (u i) (v j))
    (fun u v w => funext fun (i,j) => mul_add (u i) (v j) (w j))
    (fun c u v => funext fun (i,j) => mul_left_comm (u i) c (v j))

/-- Action on the first factor, holding the second coordinate fixed. -/
def onFst (J : Type) : Op I K →ₗ[ℂ] Op (I × J) (K × J) :=
  LinearMap.mk₂ ℂ (fun T u p => T (fun i => u (i, p.2)) p.1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun T u v => funext fun (k,j) =>
      congrFun (T.map_add (fun i => u (i,j)) (fun i => v (i,j))) k)
    (fun c T u => funext fun (k,j) =>
      congrFun (T.map_smul c (fun i => u (i,j))) k)

/-- Action on the second factor. -/
def onSnd (I : Type) : Op J K →ₗ[ℂ] Op (I × J) (I × K) :=
  LinearMap.mk₂ ℂ (fun T u p => T (fun j => u (p.1, j)) p.2)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun T u v => funext fun (i,k) =>
      congrFun (T.map_add (fun j => u (i,j)) (fun j => v (i,j))) k)
    (fun c T u => funext fun (i,k) =>
      congrFun (T.map_smul c (fun j => u (i,j))) k)

/-- Tensor product, second action first.

The order may matter on arbitrary arrays and with unbounded operators;
do not in general assume functoriality in both variables together. -/
def crossOp : Op I K →ₗ[ℂ] Op J L →ₗ[ℂ] Op (I × J) (K × L) :=
  LinearMap.mk₂ ℂ (fun T S => onFst L T ∘ₗ onSnd I S)
    (by intros; rw [map_add, LinearMap.add_comp])
    (by intros; rw [map_smul, LinearMap.smul_comp])
    (by intros; rw [map_add, LinearMap.comp_add])
    (by intros; rw [map_smul, LinearMap.comp_smul])

/-- Transpose via the matrix, so transposing twice needn't recover the original
total operator (operators with the same matrix can differ). -/
def transp : Op I J →ₗ[ℂ] Op J I :=
  liftK.comp ({
    toFun T i j := mat T j i
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } : Op I J →ₗ[ℂ] (I → J → ℂ))

/-- Row-major matrix entries as an array. -/
def vecOp : Op I J →ₗ[ℂ] Arr (J × I) where
  toFun T p := mat T p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem outer_apply (u : Arr I) (v : Arr J) (p) :
    outer u v p = u p.1 * v p.2 := rfl

theorem onFst_apply (T : Op I K) (u : Arr (I × J)) (p) :
    onFst J T u p = T (fun i => u (i, p.2)) p.1 := rfl

theorem onSnd_apply (T : Op J K) (u : Arr (I × J)) (p) :
    onSnd I T u p = T (fun j => u (p.1, j)) p.2 := rfl

theorem crossOp_eq (T : Op I K) (S : Op J L) :
    crossOp T S = onFst L T ∘ₗ onSnd I S := rfl

theorem transp_eq (T : Op I J) :
    transp T = liftK (fun i j => mat T j i) := rfl

theorem vecOp_apply (T : Op I J) (p) :
    vecOp T p = mat T p.1 p.2 := rfl

theorem outer_unit_unit (i : I) (j : J) : outer (unit i) (unit j) = unit (i,j) := by
  classical
  funext ⟨k,l⟩
  by_cases h : k = i <;> simp [outer_apply, unit_apply, h]

theorem onFst_id :
    onFst J (LinearMap.id : Op I I) = LinearMap.id := rfl

theorem onSnd_id :
    onSnd I (LinearMap.id : Op J J) = LinearMap.id := rfl

theorem onFst_comp (T : Op K L) (S : Op I K) :
    onFst J (T ∘ₗ S) = onFst J T ∘ₗ onFst J S := rfl

theorem onSnd_comp (T : Op K L) (S : Op J K) :
    onSnd I (T ∘ₗ S) = onSnd I T ∘ₗ onSnd I S := rfl

theorem onFst_outer (T : Op I K) (u : Arr I) (v : Arr J) :
    onFst J T (outer u v) = outer (T u) v := by
  funext ⟨k,j⟩
  rw [onFst_apply]
  have e : (fun i => outer u v (i,j)) = v j • u := funext fun i => mul_comm (u i) (v j)
  change T (fun i => outer u v (i,j)) k = _
  rw [e, map_smul]
  exact mul_comm (v j) (T u k)

theorem onSnd_outer (T : Op J K) (u : Arr I) (v : Arr J) :
    onSnd I T (outer u v) = outer u (T v) :=
  funext fun (i,k) => congrFun (T.map_smul (u i) v) k

theorem crossOp_outer (T : Op I K) (S : Op J L) (u : Arr I) (v : Arr J) :
    crossOp T S (outer u v) = outer (T u) (S v) := by
  rw [crossOp_eq, LinearMap.comp_apply, onSnd_outer, onFst_outer]

theorem mat_onFst (T : Op I K) (p) (q : I × J) :
    mat (onFst J T) p q = mat T p.1 q.1 * unit q.2 p.2 := by
  rcases q with ⟨i,j⟩
  rw [mat, ← outer_unit_unit, onFst_outer]
  rfl

theorem mat_onSnd (T : Op J K) (p) (q : I × J) :
    mat (onSnd I T) p q = unit q.1 p.1 * mat T p.2 q.2 := by
  rcases q with ⟨i,j⟩
  rw [mat, ← outer_unit_unit, onSnd_outer]
  rfl

theorem mat_crossOp (T : Op I K) (S : Op J L) (p q) :
    mat (crossOp T S) p q = mat T p.1 q.1 * mat S p.2 q.2 := by
  rcases q with ⟨i,j⟩
  rw [mat, ← outer_unit_unit, crossOp_outer]
  rfl

@[simp] theorem mat_transp (T : Op I J) (i j) :
    mat (transp T) i j = mat T j i := by
  rw [transp_eq, mat_liftK]

theorem vecOp_comp (T : Op J K) (S : Op I J) :
    vecOp (T ∘ₗ S) = onFst I T (vecOp S) := rfl

attribute [irreducible] crossOp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
