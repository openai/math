module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Minor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TensorBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.StepZip

/-! Representations on words: elementary properties. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
variable (d : Bool) (s : Step n E) (A B : Word n E) (g k : D n E R)

lemma leg_one : leg d (1 : InvMat n R) = 1 := by simp [leg]

lemma leg_mul (g k : InvMat n R) : leg d (g * k) = leg d g * leg d k := by
  unfold leg
  split <;> simp

lemma leg_not (g : InvMat n R) : leg (!d) g = (leg d g⁻¹)ᵀ := by
  cases d <;> simp [leg]

lemma exterior_one : exterior s (1 : D n E R) = 1 := by
  rw [exterior, Pi.one_apply, leg_one, compound_one]

lemma exterior_mul : exterior s (g * k) = exterior s g * exterior s k := by
  simp only [exterior, Pi.mul_apply, leg_mul, compound_mul]

lemma exterior_rev : exterior s.rev g = (exterior s g⁻¹)ᵀ := by
  simp only [exterior, rev_down, leg_not, compound_transpose]
  rfl

lemma rho_apply (i j : Idxs A) :
    rho A g i j = ∏ t, exterior (A.get t) g (i t) (j t) := rfl

lemma rho_one : rho A (1 : D n E R) = 1 := by
  ext i j
  simp only [rho_apply, exterior_one, Matrix.one_apply, pi_delta]

lemma rho_mul : rho A (g * k) = rho A g * rho A k := by
  ext i j
  simp only [rho_apply, exterior_mul, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

lemma rho_nil : rho [] g = 1 := by
  ext i j
  rw [rho_apply, Matrix.one_apply, Idxs.eq_empty i, Idxs.eq_empty j, ite_eq_left rfl]
  exact Fin.prod_univ_zero _

lemma rho_single (i j : s.Idx) :
    rho [s] g (Idxs.singleton s i) (Idxs.singleton s j) = exterior s g i j :=
  Idxs.prod₂_singleton (fun t => exterior t g) ..

lemma rho_append : rho (A ++ B) g = tensor (rho A g) (rho B g) := by
  ext i j
  obtain ⟨_, _, rfl⟩ := split i
  obtain ⟨_, _, rfl⟩ := split j
  rw [tensor_apply]
  exact Idxs.prod₂_join (fun t => exterior t g) ..

lemma rho_dual : rho (dual A) g = dualMat (rho A g⁻¹) := by
  ext i j
  obtain ⟨_, rfl⟩ := (Idxs.dual A).surjective i
  obtain ⟨_, rfl⟩ := (Idxs.dual A).surjective j
  rw [dualMat_apply, rho_apply, Idxs.prod₂_dual (fun t => exterior t g)]
  simp only [exterior_rev, Matrix.transpose_apply, rho_apply]

lemma rho_relabel (θ : E → E) : rho (relabel θ A) g = rename θ (rho A (g ∘ θ)) := by
  ext i j
  obtain ⟨_, rfl⟩ := (Idxs.rename θ A).surjective i
  obtain ⟨_, rfl⟩ := (Idxs.rename θ A).surjective j
  rw [rename_apply]
  exact Idxs.prod₂_rename (fun t => exterior t g) ..

section BaseChange
variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F)

lemma map_leg (x : InvMat n R) :
    (leg d x).map φ = leg d (mapInvMat φ x) := by
  cases d <;> rfl

lemma map_exterior : (exterior s g).map φ = exterior s (mapD φ g) := by
  rw [exterior, map_compound, map_leg]; rfl

lemma map_rho : (rho A g).map φ = rho A (mapD φ g) := by
  ext i j
  simp only [Matrix.map_apply, rho_apply, map_prod, ← map_exterior (φ := φ)]

lemma map_arrow (θ : Equiv.Perm E) :
    (arrow θ A g).map φ = arrow θ A (mapD φ g) := by
  unfold arrow
  rw [← map_rho (φ := φ)]
  rfl

lemma map_turn (θ : Equiv.Perm E) :
    (turn θ A B g).map φ = turn θ A B (mapD φ g) := by
  simp only [turn, Matrix.map_mul, map_tensor, map_swap, map_arrow]
  rw [Matrix.map_one φ (map_zero φ) (map_one φ)]

lemma map_coeff (θ : Equiv.Perm E) :
    (coeff θ A g).map φ = coeff θ A (mapD φ g) := by
  simp only [coeff, Matrix.map_mul, map_turn, map_cup]

end BaseChange

/-- Transpose on dual group points. -/
def transD : D n E R :=
  fun σ => {
    val := (g σ).valᵀ
    inv := ((g σ)⁻¹).valᵀ
    val_inv := by rw [← Matrix.transpose_mul]; simp
    inv_val := by rw [← Matrix.transpose_mul]; simp
  }

lemma leg_transD (σ : E) : leg d (transD g σ) = (leg d (g σ))ᵀ := by
  cases d <;> rfl

lemma rho_transD : rho A (transD g) = (rho A g)ᵀ := by
  ext i j
  simp only [rho_apply, exterior, leg_transD, compound_transpose, Matrix.transpose_apply]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
