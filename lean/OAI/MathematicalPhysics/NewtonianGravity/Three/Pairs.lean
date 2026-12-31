module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.UBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.LiftBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Identification of block coordinates -/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Two

/-- Standard symplectic form on the block of `d` conjugate pairs. -/
def pairsForm (d : ℕ) : Symp.Bil (Pairs d ℝ) :=
  Pairs.bracket.toContinuousBilinearMap

theorem pairsForm_apply (d : ℕ) (x y : Pairs d ℝ) :
    pairsForm d x y = Pairs.bracket x y := rfl

theorem pairsForm_isSymp (d : ℕ) : Symp.IsSymp (pairsForm d) where
  skew x y := (Pairs.bracket_swap y x).symm
  injective _ _ h := Sp.bracket_ext fun x => DFunLike.congr_fun h x

def pairsPC (d : ℕ) : Pairs d ℝ ≃ₗᵢ[ℝ] PC d where
  toFun z := (fun i => z (.inl i), fun i => z (.inr i))
  invFun x := Sum.elim x.1 x.2
  left_inv z := by funext a; cases a <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    rw [Prod.norm_def]
    apply le_antisymm
    · apply max_le
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr (fun i => norm_le_pi_norm z (.inl i))
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr (fun i => norm_le_pi_norm z (.inr i))
    · refine (pi_norm_le_iff_of_nonneg (le_sup_of_le_left (norm_nonneg _))).mpr ?_
      rintro (i | i)
      · exact le_sup_of_le_left (norm_le_pi_norm (fun j => z (.inl j)) i)
      · exact le_sup_of_le_right (norm_le_pi_norm (fun j => z (.inr j)) i)

variable {d : ℕ} (z : Pairs d ℝ) (x : PC d)

@[simp] theorem fst_pairsPC : (pairsPC d z).1 = fun i => z (.inl i) := rfl
@[simp] theorem snd_pairsPC : (pairsPC d z).2 = fun i => z (.inr i) := rfl
@[simp] theorem pairsPC_symm_inl (i) : (pairsPC d).symm x (.inl i) = x.1 i := rfl
@[simp] theorem pairsPC_symm_inr (i) : (pairsPC d).symm x (.inr i) = x.2 i := rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three
