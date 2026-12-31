module

public import OAI.NumberTheory.Langlands.BiproData
public import OAI.NumberTheory.Langlands.BiproData.AbelBiproMat
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Tensors of matrices
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [QLinear C] [SemTensor C]
variable {ι : Type*} {ι' : Type*} {κ : Type*} {κ' : Type*}
variable [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] {X X' Y Y' : C}

theorem mat_kronecker (P : BiproData (fun _ : ι => X)) (P' : BiproData (fun _ : ι' => X'))
    (Q : BiproData (fun _ : κ => Y)) (Q' : BiproData (fun _ : κ' => Y'))
    (M : Matrix κ ι ℚ) (N : Matrix κ' ι' ℚ) (f : Mor X Y) (g : Mor X' Y') :
    (P.tensor P').mat (Q.tensor Q') (Matrix.kronecker M N) (f ⊗ₐ g) =
      P.mat Q M f ⊗ₐ P'.mat Q' N g := by
  symm
  rw [eq_mat_iff (P.tensor P') (Q.tensor Q')]
  intro j i
  change P.incl _ ⊗ₐ P'.incl _ ≫ₐ _ ⊗ₐ _ ≫ₐ Q.proj _ ⊗ₐ Q'.proj _ =
    (M _ _ * N _ _) • (f ⊗ₐ g)
  rw [tMap_seq_tMap, tMap_seq_tMap, mat_spec, mat_spec, mul_smul]
  rw [← tMapRight_apply, map_rat_smul, tMapRight_apply, ← tMapLeft_apply,
    map_rat_smul, tMapLeft_apply]

end OAI.NumberTheory.Langlands.BiproData
