module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI

/-!
# Internal Chern and projective space calculation interface
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space HTheory

/-- Filtered first Chern class. -/
structure First (K : Type) [Field K] where
  c (X : Over (spec K)) : Pic X.left →+ H (tail 1) X 2
  pull_c : ∀ {X Y : Over (spec K)} [IsScheme X.left] [IsScheme Y.left]
    (f : Y ⟶ X) (L), pull _ f 2 (c X L) = c Y (Pic.pull f.left L)

namespace First

variable {K : Type} [Field K] (F : First K)
variable {X Y : Over (spec K)}

def chern : Chern K :=
  fun X => (lower (full_tail 1) X 2).toAddMonoidHom.comp (F.c X)

lemma pull_chern [IsScheme X.left] [IsScheme Y.left] (f : Y ⟶ X) (L) :
    pull full f 2 (F.chern X L) = F.chern Y (Pic.pull f.left L) :=
  (pull_lower f (full_tail _) _).trans (by rw [F.pull_c]; rfl)

def pow (X : Over (spec K)) (L : Pic X.left) : (i : ℕ) → H (tail i) X (2*i)
  | 0 => unit X
  | i+1 => cup (tails le_rfl) X (by omega) (pow X L i) (F.c X L)

lemma pull_pow [IsScheme X.left] [IsScheme Y.left] (f : Y ⟶ X) (L i) :
    pull (tail i) f _ (F.pow X L i) = F.pow Y (Pic.pull f.left L) i := by
  induction i with
  | zero => exact pull_unit f
  | succ i ih => rw [pow,pow, pull_cup, ih,F.pull_c]

lemma lower_pow (L : Pic X.left) (i) :
    lower (full_tail i) X _ (F.pow X L i) = (alg X).pow (F.chern X L) i := by
  induction i with
  | zero => exact lower_id (unit X)
  | succ i ih =>
    rw [pow,GAlg.pow_succ,lower_cup _ (self full) (full_tail i) (full_tail 1), ih]
    rfl

lemma pow_one (L : Pic X.left) : F.pow X L 1 = F.c X L :=
  unit_cup (F.c X L)

structure Proj : Prop where
  main (d i : ℕ) (hi : i < d) (p : ℕ) (l : p ≤ i) :
    Function.Bijective (fun a : K => a • lower (tail_le l) (proj K d) _
      (F.pow _ (projO K d) i))
  off (d : ℕ) (hd : 0 < d) (p n : ℕ) :
    (¬ ∃ i < d, p ≤ i ∧ n = 2*i) → ∀ x : H (tail p) (proj K d) n, x = 0

variable {F} in
lemma Proj.normalize (h : F.Proj) :
    Function.Bijective (fun a : K => a • F.chern (proj K 2) (projO K 2)) := by
  have t := h.main 2 1 (by decide) 0 (by decide)
  rw [F.pow_one] at t
  exact t

end First
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
