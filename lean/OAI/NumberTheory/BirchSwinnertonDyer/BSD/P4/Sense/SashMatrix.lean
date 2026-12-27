module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sash

/-! # Matrices with spectator factor -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open scoped Kronecker

variable {X Y X' Y' D R : Type*} [DecidableEq D] [Semiring R]

/-- Add a spectator to row and column indices. -/
def flank (a : X' ≃ X × D) (b : Y' ≃ Y × D)
    (M : Matrix Y X R) : Matrix Y' X' R :=
  (M ⊗ₖ 1).submatrix b a

lemma flank_apply (a : X' ≃ X × D) (b : Y' ≃ Y × D)
    (M : Matrix Y X R) (j : Y) (i : X) (c d : D) :
    flank a b M (b.symm (j,c)) (a.symm (i,d)) =
      if c = d then M j i else 0 := by
  simp [flank, Matrix.one_apply]

lemma flank_unit (M : Matrix Y X R) :
    flank (Equiv.prodPUnit.{0} _).symm (Equiv.prodPUnit _).symm M = M := by
  ext; simp [flank]

lemma flank_right (M : Matrix Y X R) :
    flank (D:=D) (Equiv.prodComm ..) (Equiv.prodComm ..) M = 1 ⊗ₖ M := by
  ext; simp [flank, Matrix.one_apply]

lemma flank_left (M : Matrix Y X R) :
    flank (D:=D) (Equiv.refl _) (Equiv.refl _) M = M ⊗ₖ 1 := rfl

variable (a : X' ≃ X × D) (b : Y' ≃ Y × D) (M : Matrix Y X R)

lemma flank_map {A : Type*} [Semiring A] (f : R → A) (h : f 0 = 0) :
    (flank a b M).map f = flank a b (M.map f) := by
  ext j i
  obtain ⟨⟨j,c⟩,rfl⟩ := b.symm.surjective j
  obtain ⟨⟨i,d⟩,rfl⟩ := a.symm.surjective i
  simp only [Matrix.map_apply, flank_apply]
  split
  · rfl
  exact h

lemma flank_sum {A : Type*} [AddCommMonoid A] [Fintype X] [Fintype X'] [Fintype D]
    (f : X' → R → A) (hf : ∀ i, f i 0 = 0) (j : Y) (c : D) :
    ∑ i, f i (flank a b M (b.symm (j,c)) i) =
      ∑ i, f (a.symm (i,c)) (M j i) := by
  rw [← a.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [flank_apply]
  rw [Finset.sum_eq_single c, ite_eq_left rfl]
  · intro d _ hd; rw [ite_eq_right (Ne.symm hd), hf]
  · simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
